import Std

/-!
# Complete binary fair division for two agents
A report is any subset of Fin m. Allocations are specified
by the first bundle, with the second bundle always its full complement.
No computational oracle, SAT instance or upper bound on m is used.
-/

namespace BinaryFairDivision
open Classical
noncomputable section

abbrev SetOfGoods (m : Nat) := Fin m → Prop
abbrev Rule (m : Nat) := SetOfGoods m → SetOfGoods m → SetOfGoods m
variable {m : Nat}

def card (p : SetOfGoods m) : Nat :=
  (List.finRange m).countP (fun i => decide (p i))

def other (x : SetOfGoods m) : SetOfGoods m := fun i => ¬ x i

def value (a x : SetOfGoods m) : Nat := card (fun i => a i ∧ x i)

def EnvyUpToOne (a x y : SetOfGoods m) : Prop :=
  value a y ≤ value a x ∨
    ∃ i, y i ∧ value a (fun j => y j ∧ j ≠ i) ≤ value a x

def Partition (x y : SetOfGoods m) : Prop :=
  ∀ i, (x i ∨ y i) ∧ ¬ (x i ∧ y i)

/-- Competing allocations may even leave goods unassigned. -/
def ParetoOptimal (a b x y : SetOfGoods m) : Prop :=
  ∀ u v : SetOfGoods m, (∀ i, ¬ (u i ∧ v i)) →
    value a x ≤ value a u → value b y ≤ value b v →
    value a x = value a u ∧ value b y = value b v

def Strategyproof (f : Rule m) : Prop :=
  (∀ a a' b, value a (f a' b) ≤ value a (f a b)) ∧
  (∀ a b b', value b (other (f a b')) ≤ value b (other (f a b)))

theorem card_mono {p q : SetOfGoods m} (h : ∀ i, p i → q i) :
    card p ≤ card q := by
  apply List.countP_mono_left
  intro i _
  simpa using h i

theorem card_congr {p q : SetOfGoods m} (h : ∀ i, p i ↔ q i) :
    card p = card q :=
  congrArg card (funext fun i => propext (h i))

theorem card_zero {p : SetOfGoods m} (h : ∀ i, ¬ p i) : card p = 0 := by
  apply List.countP_eq_zero.mpr
  intro i _
  simpa using h i

theorem card_single (i : Fin m) : card (fun j => j = i) = 1 := by
  unfold card
  induction m with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.finRange_succ, List.countP_cons, List.countP_map]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [Function.comp_def, Fin.succ_ne_zero]
    · simp only [decide_eq_true_eq, Ne.symm (Fin.succ_ne_zero k), if_false, Nat.add_zero]
      refine Eq.trans (List.countP_congr ?_) (ih k)
      intro v _
      simp

theorem card_sum {p q t : SetOfGoods m}
    (disj : ∀ i, ¬ (p i ∧ q i)) (cover : ∀ i, t i ↔ p i ∨ q i) :
    card t = card p + card q := by
  unfold card
  induction List.finRange m with
  | nil => simp
  | cons i l ih =>
    simp only [List.countP_cons, decide_eq_true_eq, ih]
    have hi := disj i
    rw [cover i]
    split <;> split <;> split <;> grind

theorem card_split (p q : SetOfGoods m) :
    card p = card (fun i => p i ∧ q i) + card (fun i => p i ∧ ¬ q i) := by
  apply card_sum
  · intro i; grind
  · intro i; grind

theorem card_drop {p : SetOfGoods m} {i : Fin m} (hi : p i) :
    card p = card (fun j => p j ∧ j ≠ i) + 1 := by
  rw [card_split p (fun j => j = i)]
  have e : card (fun j => p j ∧ j = i) = 1 := by
    rw [← card_single i]
    exact card_congr (fun j => ⟨And.right, fun h => ⟨h.symm ▸ hi, h⟩⟩)
  rw [e, Nat.add_comm]


/-- An orientation of the goods. Both directions will use the same lemmas. -/
structure Axis (m : Nat) where
  r : Fin m → Fin m → Prop
  antisymm : ∀ {i j}, r i j → r j i → i = j
  total : ∀ i j, r i j ∨ r j i
  trans : ∀ {i j k}, r i j → r j k → r i k

def forward (m : Nat) : Axis m := ⟨(· ≤ ·), Fin.le_antisymm, Fin.le_total, Fin.le_trans⟩

namespace Axis
variable (D : Axis m)

def rev : Axis m where
  r i j := D.r j i
  antisymm h k := D.antisymm k h
  total i j := D.total j i
  trans h k := D.trans k h

theorem refl (i : Fin m) : D.r i i := (D.total i i).elim id id

theorem least (p : SetOfGoods m) (someP : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → D.r i j := by
  have pick : ∀ l : List (Fin m), (∃ i, i ∈ l ∧ p i) →
      ∃ i, p i ∧ ∀ j, j ∈ l → p j → D.r i j := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      by_cases tail : ∃ i, i ∈ l ∧ p i
      · obtain ⟨i, hi, ht⟩ := ih tail
        by_cases ha : p a ∧ D.r a i
        · refine ⟨a, ha.1, ?_⟩
          intro j hj hp
          rcases List.mem_cons.mp hj with rfl | hj
          · exact D.refl _
          · exact D.trans ha.2 (ht _ hj hp)
        · refine ⟨i, hi, ?_⟩
          intro j hj hp
          rcases List.mem_cons.mp hj with rfl | hj
          · exact (D.total i _).resolve_right (fun h' => ha ⟨hp,h'⟩)
          · exact ht _ hj hp
      · obtain ⟨i, hi, pi⟩ := h
        have eq : i = a := (List.mem_cons.mp hi).resolve_right fun h' => tail ⟨i,h',pi⟩
        subst i
        refine ⟨a, pi, ?_⟩
        intro j hj hp
        have hj' := (List.mem_cons.mp hj).resolve_right fun h' => tail ⟨j,h',hp⟩
        subst j
        exact D.refl _
  have mem : ∀ j : Fin m, j ∈ List.finRange m := by
    intro j
    have h := card_single j
    unfold card at h
    obtain ⟨k,hk,e⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one h.symm)
    have eq : k = j := by simpa using e
    exact eq ▸ hk
  obtain ⟨k,pk⟩ := someP
  obtain ⟨i,hi,ht⟩ := pick (List.finRange m) ⟨k,mem _,pk⟩
  exact ⟨i,hi,fun j hj => ht j (mem j) hj⟩

def beforeEq (a : SetOfGoods m) (i : Fin m) :=
  card (fun j => a j ∧ D.r j i)

theorem monotone {i j : Fin m} (a : SetOfGoods m) (h : D.r i j) :
    D.beforeEq a i ≤ D.beforeEq a j :=
  card_mono fun _ t => ⟨t.1, D.trans t.2 h⟩

/-- δ = 0 for the first agent and 1 for the second. -/
def priority (δ : Nat) (a b : SetOfGoods m) (i : Fin m) : Prop :=
  D.beforeEq a i + δ ≤ D.rev.beforeEq b i

/-- Sole claimants win. Among two claimants, priority wins.
Among zero claimants the agent WITHOUT priority wins. -/
def take (δ : Nat) (a b : SetOfGoods m) : SetOfGoods m := fun i =>
  (a i ∧ (¬ b i ∨ D.priority δ a b i)) ∨
  (¬ a i ∧ ¬ b i ∧ ¬ D.priority δ a b i)

variable {δ : Nat} {a a' b : SetOfGoods m} {i j : Fin m}

theorem prior_mono (h : D.r i j) (hp : D.priority δ a b j) : D.priority δ a b i := by
  have u := D.monotone a h
  have v := D.rev.monotone (i := j) (j := i) b h
  unfold priority at *
  omega

theorem lost (ha : a i) (hl : ¬ D.take δ a b i) :
    b i ∧ D.rev.beforeEq b i < D.beforeEq a i + δ := by
  unfold take priority at hl
  grind

theorem won (hb : b i) (hw : D.take δ a b i) :
    a i ∧ D.priority δ a b i := by
  unfold take at hw
  grind

theorem prefix_claim (hj : D.priority δ a b j) (hij : D.r i j)
    (hw : D.take δ a b i) : a i := by
  have := D.prior_mono hij hj
  unfold take at hw
  grind


/-- All desired goods strictly before the first lost good are won. -/
theorem prefix_secure {x : SetOfGoods m} (ha : a i)
    (hmin : ∀ k, a k ∧ ¬ x k → D.r i k) (hij : D.r i j) :
    D.beforeEq a i ≤ card (fun k => (a k ∧ x k) ∧ D.r k j) + 1 := by
  unfold beforeEq
  rw [card_drop (i := i) (p := fun k => a k ∧ D.r k i) ⟨ha, D.refl i⟩]
  apply Nat.add_le_add_right
  apply card_mono
  rintro k ⟨⟨ak,hki⟩,hk⟩
  have xk : x k := by
    apply Classical.byContradiction
    intro h
    exact hk (D.antisymm hki (hmin k ⟨ak,h⟩))
  exact ⟨⟨ak,xk⟩, D.trans hki hij⟩

theorem envy_bound (δ : Nat) (a b : SetOfGoods m) :
    value a (other (D.take δ a b)) ≤ value a (D.take δ a b) + δ := by
  let x := D.take δ a b
  change card (fun k => a k ∧ ¬ x k) ≤ card (fun k => a k ∧ x k) + δ
  by_cases h : ∃ k, a k ∧ ¬ x k
  · obtain ⟨i, ⟨ai,hi⟩, hmin⟩ := D.least _ h
    have bound := (D.lost ai hi).2
    have upper : card (fun k => a k ∧ ¬ x k) ≤ D.rev.beforeEq b i :=
      card_mono (fun k hk => ⟨(D.lost hk.1 hk.2).1,hmin k hk⟩)
    have low := D.prefix_secure ai hmin (D.refl i)
    have inc : card (fun k => (a k ∧ x k) ∧ D.r k i) ≤ card (fun k => a k ∧ x k) :=
      card_mono fun _ t => t.1
    omega
  · rw [card_zero (fun k hk => h ⟨k,hk⟩)]
    omega

/-- First lost item under truth and last newly gained item under a deviation. -/
theorem truthful (δ : Nat) (a a' b : SetOfGoods m) :
    value a (D.take δ a' b) ≤ value a (D.take δ a b) := by
  let x := D.take δ a b
  let z := D.take δ a' b
  change card (fun k => a k ∧ z k) ≤ card (fun k => a k ∧ x k)
  by_cases gain : ∃ k, a k ∧ ¬ x k ∧ z k
  · obtain ⟨j, ⟨aj,hj,zj⟩, last⟩ := D.rev.least _ gain
    obtain ⟨i, ⟨ai,hi⟩, first⟩ := D.least (fun k => a k ∧ ¬ x k) ⟨j,aj,hj⟩
    have hij : D.r i j := first j ⟨aj,hj⟩
    have bound := (D.lost ai hi).2
    have bj := (D.lost aj hj).1
    have prior : D.priority δ a' b j := (D.won bj zj).2
    have low := D.prefix_secure ai first hij
    have high : card (fun k => (a k ∧ z k) ∧ D.r k j) ≤ D.beforeEq a' j :=
      card_mono fun _ hk => ⟨D.prefix_claim prior hk.2 hk.1.2,hk.2⟩
    have order := D.rev.monotone (i := j) (j := i) b hij
    have tail : card (fun k => (a k ∧ z k) ∧ ¬ D.r k j) ≤
        card (fun k => (a k ∧ x k) ∧ ¬ D.r k j) := by
      apply card_mono
      rintro k ⟨⟨ak,zk⟩,hn⟩
      have xk : x k := Classical.byContradiction fun h => hn (last k ⟨ak,h,zk⟩)
      exact ⟨⟨ak,xk⟩,hn⟩
    rw [card_split (fun k => a k ∧ z k) (fun k => D.r k j),
        card_split (fun k => a k ∧ x k) (fun k => D.r k j)]
    unfold priority at prior
    omega
  · apply card_mono
    rintro k ⟨ak,zk⟩
    exact ⟨ak,Classical.byContradiction fun h => gain ⟨k,ak,h,zk⟩⟩

end Axis

theorem other_twice (x : SetOfGoods m) : other (other x) = x := by
  funext i
  simp [other]

theorem ef1_of_bound {a x y : SetOfGoods m}
    (h : value a y ≤ value a x + 1) : EnvyUpToOne a x y := by
  by_cases nonempty : ∃ i, a i ∧ y i
  · obtain ⟨i, hi⟩ := nonempty
    refine Or.inr ⟨i,hi.2,?_⟩
    have hdrop : value a y = value a (fun j => y j ∧ j ≠ i) + 1 := by
      unfold value
      rw [card_drop (p := fun j => a j ∧ y j) hi]
      simp only [and_assoc]
    omega
  · exact Or.inl (by
      unfold value
      rw [card_zero (fun j hj => nonempty ⟨j,hj⟩)]
      omega)

theorem value_sum (a b u v : SetOfGoods m) (h : ∀ i, ¬ (u i ∧ v i)) :
    value a u + value b v = card (fun i => (a i ∧ u i) ∨ (b i ∧ v i)) := by
  symm
  apply card_sum
  · intro i t
    exact h i ⟨t.1.2,t.2.2⟩
  · intro i; rfl

/-- The second bundle is defined as the full complement of this one. -/
def rule (m : Nat) : Rule m := (forward m).take 0

theorem second (a b : SetOfGoods m) :
    other (rule m a b) = (forward m).rev.take 1 b a := by
  let d := forward m
  change other (d.take 0 a b) = d.rev.take 1 b a
  have opp (i : Fin m) : d.rev.priority 1 b a i ↔ ¬ d.priority 0 a b i := by
    change d.rev.beforeEq b i + 1 ≤ d.beforeEq a i ↔
      ¬ d.beforeEq a i + 0 ≤ d.rev.beforeEq b i
    omega
  funext i
  simp only [other, Axis.take, opp]
  grind

theorem all_assigned (a b : SetOfGoods m) :
    Partition (rule m a b) (other (rule m a b)) := by
  intro i
  exact ⟨Classical.em _,fun h => h.2 h.1⟩

theorem max_welfare (a b : SetOfGoods m) :
    value a (rule m a b) + value b (other (rule m a b)) =
      card (fun i => a i ∨ b i) := by
  rw [value_sum a b _ _ (fun i => (all_assigned a b i).2)]
  apply card_congr
  intro i
  simp only [rule, Axis.take, other]
  grind

theorem efficient (a b : SetOfGoods m) :
    ParetoOptimal a b (rule m a b) (other (rule m a b)) := by
  intro u v disj h₁ h₂
  have hu : value a u + value b v ≤ card (fun i => a i ∨ b i) := by
    rw [value_sum a b u v disj]
    exact card_mono fun _ t => t.imp And.left And.left
  have := max_welfare a b
  omega

theorem honest (m : Nat) : Strategyproof (rule m) := by
  constructor
  · exact fun a a' b => (forward m).truthful 0 a a' b
  · intro a b b'
    rw [second, second]
    exact (forward m).rev.truthful 1 b b' a

theorem first_envy_free (a b : SetOfGoods m) :
    value a (other (rule m a b)) ≤ value a (rule m a b) :=
  (forward m).envy_bound 0 a b

theorem second_envy_up_to_one (a b : SetOfGoods m) :
    EnvyUpToOne b (other (rule m a b)) (rule m a b) := by
  apply ef1_of_bound
  have e := (forward m).rev.envy_bound 1 b a
  rw [← second, other_twice] at e
  exact e

/-- Each fixed order works. The two inputs may vary independently over all
    binary additive types, including the empty type. -/
theorem complete_binary_division (m : Nat) :
    ∃ f : Rule m, Strategyproof f ∧ ∀ a b,
      Partition (f a b) (other (f a b)) ∧
      ParetoOptimal a b (f a b) (other (f a b)) ∧
      EnvyUpToOne a (f a b) (other (f a b)) ∧
      EnvyUpToOne b (other (f a b)) (f a b) :=
  ⟨rule m, honest m, fun a b =>
    ⟨all_assigned a b, efficient a b, Or.inl (first_envy_free a b),
      second_envy_up_to_one a b⟩⟩

end
end BinaryFairDivision

#print axioms BinaryFairDivision.complete_binary_division
#print axioms BinaryFairDivision.first_envy_free
#print axioms BinaryFairDivision.max_welfare
