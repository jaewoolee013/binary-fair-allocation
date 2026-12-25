/-
Two agents, binary additive valuations, m goods, every good allocated.
Lean 4 core only (no Mathlib). An allocation is X : Fin m → Bool,
`X g = true`  : good g goes to the first agent,  `X g = false` : to the second agent.
So completeness and disjointness are built into the type.
-/
namespace BinaryFair2

/-- Number of goods satisfying `p`. -/
def num {m : Nat} (p : Fin m → Bool) : Nat := (List.finRange m).countP p

/-- Value of the first agent's bundle under true preference `A`. -/
def valA {m : Nat} (A X : Fin m → Bool) : Nat := num fun g => A g && X g
/-- Value of the second agent's bundle under true preference `B`. -/
def valB {m : Nat} (B X : Fin m → Bool) : Nat := num fun g => B g && !X g

/-- EF1 of the first agent: no envy, or no envy after removing one good that the other agent holds. -/
def EF1A {m : Nat} (A X : Fin m → Bool) : Prop :=
  num (fun g => A g && !X g) ≤ valA A X ∨
  ∃ h, X h = false ∧ num (fun g => A g && (!X g && decide (g ≠ h))) ≤ valA A X
def EF1B {m : Nat} (B X : Fin m → Bool) : Prop :=
  num (fun g => B g && X g) ≤ valB B X ∨
  ∃ h, X h = true ∧ num (fun g => B g && (X g && decide (g ≠ h))) ≤ valB B X

/-- Pareto optimality among all complete allocations. -/
def PO {m : Nat} (A B X : Fin m → Bool) : Prop :=
  ¬ ∃ X' : Fin m → Bool, valA A X ≤ valA A X' ∧ valB B X ≤ valB B X' ∧
      (valA A X < valA A X' ∨ valB B X < valB B X')

abbrev Rule (m : Nat) := (Fin m → Bool) → (Fin m → Bool) → (Fin m → Bool)

def StrategyProof {m : Nat} (f : Rule m) : Prop :=
  (∀ A A' B, valA A (f A' B) ≤ valA A (f A B)) ∧
  (∀ A B B', valB B (f A B') ≤ valB B (f A B))

/-- The rule. `t = true`: the first agent holds the turn. The holder of the turn takes the
current good iff it reported 1, and then the turn moves; otherwise the other agent gets it. -/
def rule : (m : Nat) → Bool → Rule m
  | 0, _, _, _ => fun g => g.elim0
  | m+1, t, A, B => fun g =>
      let r := if t then A 0 else B 0
      Fin.cases (if r then t else !t)
        (rule m (if r then !t else t) (fun i => A i.succ) (fun i => B i.succ)) g

/-! ### Counting -/

theorem num_zero (p : Fin 0 → Bool) : num p = 0 := by simp [num]

theorem num_succ {m : Nat} (p : Fin (m+1) → Bool) :
    num p = (if p 0 then 1 else 0) + num (fun i => p i.succ) := by
  unfold num
  rw [List.finRange_succ, List.countP_cons, List.countP_map, Nat.add_comm]
  rfl

theorem num_le {m : Nat} (p q : Fin m → Bool) (h : ∀ g, p g = true → q g = true) :
    num p ≤ num q := by
  unfold num
  exact List.countP_mono_left (fun x _ hx => h x hx)

theorem num_add {m : Nat} (p q r : Fin m → Bool)
    (h : ∀ g, (if p g then 1 else 0) + (if q g then 1 else 0) = (if r g then 1 else 0 : Nat)) :
    num p + num q = num r := by
  induction m with
  | zero => simp [num_zero]
  | succ m ih =>
    rw [num_succ p, num_succ q, num_succ r]
    have h0 := h 0
    have := ih (fun i => p i.succ) (fun i => q i.succ) (fun i => r i.succ) (fun g => h g.succ)
    omega

/-- Removing one good lowers a count by exactly one. -/
theorem num_remove {m : Nat} (p : Fin m → Bool) (h : Fin m) (hp : p h = true) :
    num (fun g => p g && decide (g ≠ h)) + 1 = num p := by
  induction m with
  | zero => exact h.elim0
  | succ m ih =>
    rw [num_succ, num_succ p]
    cases h using Fin.cases with
    | zero =>
      have e : (fun i : Fin m => p i.succ && decide (i.succ ≠ 0)) = fun i => p i.succ := by
        funext i; simp [Fin.succ_ne_zero]
      rw [e]; simp [hp]; omega
    | succ j =>
      have : num (fun i : Fin m => p i.succ && decide (i ≠ j)) + 1 = num (fun i => p i.succ) :=
        ih (fun i => p i.succ) j hp
      have e : (fun i : Fin m => p i.succ && decide (i.succ ≠ j.succ))
          = fun i => p i.succ && decide (i ≠ j) := by
        funext i; simp [Fin.succ_inj]
      have e0 : (decide ((0 : Fin (m+1)) ≠ j.succ)) = true := by
        simp [Ne, (Fin.succ_ne_zero j).symm]
      rw [e, e0]; simp only [Bool.and_true]; omega

theorem exists_of_num_pos {m : Nat} (p : Fin m → Bool) (h : 0 < num p) : ∃ g, p g = true := by
  unfold num at h
  obtain ⟨g, _, hg⟩ := List.countP_pos_iff.mp h
  exact ⟨g, hg⟩

/-! ### One step of the rule -/

theorem valA_rule_succ {m : Nat} (t : Bool) (T A B : Fin (m+1) → Bool) :
    valA T (rule (m+1) t A B) =
      (if T 0 && (if (if t then A 0 else B 0) then t else !t) then 1 else 0) +
      valA (fun i => T i.succ)
        (rule m (if (if t then A 0 else B 0) then !t else t) (fun i => A i.succ) (fun i => B i.succ)) := by
  unfold valA; rw [num_succ]; rfl

theorem valB_rule_succ {m : Nat} (t : Bool) (T A B : Fin (m+1) → Bool) :
    valB T (rule (m+1) t A B) =
      (if T 0 && !(if (if t then A 0 else B 0) then t else !t) then 1 else 0) +
      valB (fun i => T i.succ)
        (rule m (if (if t then A 0 else B 0) then !t else t) (fun i => A i.succ) (fun i => B i.succ)) := by
  unfold valB; rw [num_succ]; rfl

/-! ### Strategyproofness: holding the turn is worth 0 or 1 -/

theorem turnA {m : Nat} (A B : Fin m → Bool) :
    valA A (rule m false A B) ≤ valA A (rule m true A B) ∧
    valA A (rule m true A B) ≤ valA A (rule m false A B) + 1 := by
  induction m with
  | zero => simp [valA, num_zero]
  | succ m ih =>
    have := ih (fun i => A i.succ) (fun i => B i.succ)
    rw [valA_rule_succ, valA_rule_succ]
    cases hA : A 0 <;> cases hB : B 0 <;> simp <;> omega

theorem turnB {m : Nat} (A B : Fin m → Bool) :
    valB B (rule m true A B) ≤ valB B (rule m false A B) ∧
    valB B (rule m false A B) ≤ valB B (rule m true A B) + 1 := by
  induction m with
  | zero => simp [valB, num_zero]
  | succ m ih =>
    have := ih (fun i => A i.succ) (fun i => B i.succ)
    rw [valB_rule_succ, valB_rule_succ]
    cases hA : A 0 <;> cases hB : B 0 <;> simp <;> omega

theorem spA {m : Nat} (t : Bool) (A A' B : Fin m → Bool) :
    valA A (rule m t A' B) ≤ valA A (rule m t A B) := by
  induction m generalizing t with
  | zero => simp [valA, num_zero]
  | succ m ih =>
    have h1 := ih true (fun i => A i.succ) (fun i => A' i.succ) (fun i => B i.succ)
    have h0 := ih false (fun i => A i.succ) (fun i => A' i.succ) (fun i => B i.succ)
    have := turnA (fun i => A i.succ) (fun i => B i.succ)
    rw [valA_rule_succ, valA_rule_succ]
    cases t <;> cases hA : A 0 <;> cases hA' : A' 0 <;> cases hB : B 0 <;> simp <;> omega

theorem spB {m : Nat} (t : Bool) (A B B' : Fin m → Bool) :
    valB B (rule m t A B') ≤ valB B (rule m t A B) := by
  induction m generalizing t with
  | zero => simp [valB, num_zero]
  | succ m ih =>
    have h1 := ih true (fun i => A i.succ) (fun i => B i.succ) (fun i => B' i.succ)
    have h0 := ih false (fun i => A i.succ) (fun i => B i.succ) (fun i => B' i.succ)
    have := turnB (fun i => A i.succ) (fun i => B i.succ)
    rw [valB_rule_succ, valB_rule_succ]
    cases t <;> cases hB : B 0 <;> cases hB' : B' 0 <;> cases hA : A 0 <;> simp <;> omega

/-! ### Envy: at most 1, and none for the starter -/

theorem envyA {m : Nat} (t : Bool) (A B : Fin m → Bool) :
    num (fun g => A g && !(rule m t A B) g) ≤ valA A (rule m t A B) + (if t then 0 else 1) := by
  have key : ∀ (m : Nat) (t : Bool) (A B : Fin m → Bool),
      valB A (rule m t A B) ≤ valA A (rule m t A B) + (if t then 0 else 1) := by
    intro m
    induction m with
    | zero => intro t A B; simp [valB, num_zero]
    | succ m ih =>
      intro t A B
      have h1 := ih true (fun i => A i.succ) (fun i => B i.succ)
      have h0 := ih false (fun i => A i.succ) (fun i => B i.succ)
      simp at h1 h0
      rw [valA_rule_succ, valB_rule_succ]
      cases t <;> cases hA : A 0 <;> cases hB : B 0 <;> simp <;> omega
  exact key m t A B

theorem envyB {m : Nat} (t : Bool) (A B : Fin m → Bool) :
    num (fun g => B g && (rule m t A B) g) ≤ valB B (rule m t A B) + (if t then 1 else 0) := by
  have key : ∀ (m : Nat) (t : Bool) (A B : Fin m → Bool),
      valA B (rule m t A B) ≤ valB B (rule m t A B) + (if t then 1 else 0) := by
    intro m
    induction m with
    | zero => intro t A B; simp [valA, num_zero]
    | succ m ih =>
      intro t A B
      have h1 := ih true (fun i => A i.succ) (fun i => B i.succ)
      have h0 := ih false (fun i => A i.succ) (fun i => B i.succ)
      simp at h1 h0
      rw [valA_rule_succ, valB_rule_succ]
      cases t <;> cases hA : A 0 <;> cases hB : B 0 <;> simp <;> omega
  exact key m t A B

theorem ef1A_of_gap {m : Nat} (A X : Fin m → Bool)
    (h : num (fun g => A g && !X g) ≤ valA A X + 1) : EF1A A X := by
  by_cases h0 : num (fun g => A g && !X g) ≤ valA A X
  · exact Or.inl h0
  · obtain ⟨g, hg⟩ := exists_of_num_pos (fun g => A g && !X g) (by omega)
    refine Or.inr ⟨g, ?_, ?_⟩
    · simp at hg; exact hg.2
    · have := num_remove (fun g => A g && !X g) g hg
      simp only [Bool.and_assoc] at this
      omega

theorem ef1B_of_gap {m : Nat} (B X : Fin m → Bool)
    (h : num (fun g => B g && X g) ≤ valB B X + 1) : EF1B B X := by
  by_cases h0 : num (fun g => B g && X g) ≤ valB B X
  · exact Or.inl h0
  · obtain ⟨g, hg⟩ := exists_of_num_pos (fun g => B g && X g) (by omega)
    refine Or.inr ⟨g, ?_, ?_⟩
    · simp at hg; exact hg.2
    · have := num_remove (fun g => B g && X g) g hg
      simp only [Bool.and_assoc] at this
      omega

/-! ### Pareto optimality: the sum of values is the number of goods wanted by someone -/

theorem sum_rule {m : Nat} (t : Bool) (A B : Fin m → Bool) :
    valA A (rule m t A B) + valB B (rule m t A B) = num (fun g => A g || B g) := by
  induction m generalizing t with
  | zero => simp [valA, valB, num_zero]
  | succ m ih =>
    have h1 := ih true (fun i => A i.succ) (fun i => B i.succ)
    have h0 := ih false (fun i => A i.succ) (fun i => B i.succ)
    rw [valA_rule_succ, valB_rule_succ, num_succ]
    cases t <;> cases hA : A 0 <;> cases hB : B 0 <;> simp <;> omega

theorem sum_le {m : Nat} (A B X : Fin m → Bool) :
    valA A X + valB B X ≤ num (fun g => A g || B g) := by
  have e := num_add (fun g => A g && X g) (fun g => B g && !X g)
    (fun g => (A g && X g) || (B g && !X g)) (by
      intro g; cases hA : A g <;> cases hB : B g <;> cases hX : X g <;> simp [hA, hB, hX])
  have l := num_le (fun g => (A g && X g) || (B g && !X g)) (fun g => A g || B g) (by
      intro g; cases hA : A g <;> cases hB : B g <;> cases hX : X g <;> simp [hA, hB, hX])
  unfold valA valB; omega

theorem po_rule {m : Nat} (t : Bool) (A B : Fin m → Bool) : PO A B (rule m t A B) := by
  rintro ⟨X', h1, h2, h3⟩
  have := sum_rule t A B
  have := sum_le A B X'
  omega

/-! ### Main theorem -/

theorem rule_works (m : Nat) (t : Bool) :
    (∀ A B, EF1A A (rule m t A B) ∧ EF1B B (rule m t A B) ∧ PO A B (rule m t A B)) ∧
    StrategyProof (rule m t) := by
  refine ⟨fun A B => ⟨?_, ?_, po_rule t A B⟩, fun A A' B => spA t A A' B, fun A B B' => spB t A B B'⟩
  · apply ef1A_of_gap; have := envyA t A B; cases t <;> simp at this <;> omega
  · apply ef1B_of_gap; have := envyB t A B; cases t <;> simp at this <;> omega

/-- For every finite number of goods there is a rule that allocates every good and is
EF1, Pareto optimal and strategyproof on the full domain of binary reports. -/
theorem main (m : Nat) : ∃ f : Rule m,
    (∀ A B, EF1A A (f A B) ∧ EF1B B (f A B) ∧ PO A B (f A B)) ∧ StrategyProof f :=
  ⟨rule m true, rule_works m true⟩

/-- Bonus: the agent who starts has no envy at all. -/
theorem starter_envy_free {m : Nat} (A B : Fin m → Bool) :
    num (fun g => A g && !(rule m true A B) g) ≤ valA A (rule m true A B) := by
  simpa using envyA true A B

end BinaryFair2

#print axioms BinaryFair2.main
#print axioms BinaryFair2.rule_works
#print axioms BinaryFair2.starter_envy_free
