import Neutral

/-! Translate the numerical threshold into literal EF1 (when the other
bundle is nonempty), PO against all disjoint partial allocations, and
invariance of both utilities under permutation of the list of report pairs. -/
open BinaryFair2
namespace Neutral
variable {m : Nat}

def rows (a b : Bits m) := (List.finRange m).map fun i => (a i,b i)
def Renaming (f : Rule m) : Prop :=
  ∀ a b c d, (rows a b).Perm (rows c d) →
    valA a (f a b) = valA c (f c d) ∧ valB b (f a b) = valB d (f c d)

theorem counts (a b : Bits m) :
    let r := rows a b
    r.count (true,true) = valA a b ∧
    r.count (true,false) + valA a b = num a ∧
    r.count (false,true) + valA a b = num b ∧
    r.count (false,false) + num a + num b = m + valA a b := by
  dsimp only [rows]
  simp only [List.count_eq_countP, List.countP_map]
  change num (fun i => (a i,b i) == (true,true)) = valA a b ∧
    num (fun i => (a i,b i) == (true,false)) + valA a b = num a ∧
    num (fun i => (a i,b i) == (false,true)) + valA a b = num b ∧
    num (fun i => (a i,b i) == (false,false)) + num a + num b = m + valA a b
  refine ⟨?_,?_,?_,?_⟩
  · unfold valA; congr 1; funext i; cases a i <;> cases b i <;> rfl
  · apply num_add; intro i; cases a i <;> cases b i <;> rfl
  · apply num_add; intro i; cases a i <;> cases b i <;> rfl
  · have union : num (fun i => (a i,b i) == (false,false)) + num (fun i => a i || b i)
        = num (fun _ : Fin m => true) := by
      apply num_add; intro i; cases a i <;> cases b i <;> rfl
    have two : num a + valB b a = num (fun i => a i || b i) := by
      apply num_add; intro i; cases a i <;> cases b i <;> rfl
    have order : valA a b = valA b a := by
      unfold valA; congr 1; funext i; exact Bool.and_comm _ _
    have tot : num (fun _ : Fin m => true) = m := by simp [num]
    have := split b a
    omega

theorem perm_iff (a b c d : Bits m) :
    (rows a b).Perm (rows c d) ↔ stats a b = stats c d := by
  have h := counts a b
  have k := counts c d
  rw [List.perm_iff_count]
  simp only [stats,Prod.mk.injEq]
  constructor
  · intro p
    have p₁ := p (true,true)
    have p₂ := p (true,false)
    have p₃ := p (false,true)
    omega
  · intro e pair
    rcases pair with ⟨_ | _,_ | _⟩ <;> omega

def LiteralEF1 (a x y : Bits m) :=
  (∃ i, y i = true) → ∃ i, y i = true ∧
    num (fun j => (a j && y j) && decide (j ≠ i)) ≤ valA a x

theorem gap_iff (a x y : Bits m) :
    LiteralEF1 a x y ↔ valA a y ≤ valA a x + 1 := by
  let p := fun i => a i && y i
  change LiteralEF1 a x y ↔ num p ≤ valA a x + 1
  constructor
  · intro h
    by_cases hi : 0 < num p
    · obtain ⟨j,hj⟩ := exists_of_num_pos p hi
      obtain ⟨i, _, g⟩ := h ⟨j,(Bool.and_eq_true _ _ |>.mp hj).2⟩
      change num (fun j => p j && decide (j ≠ i)) ≤ valA a x at g
      by_cases hb : p i = true
      · have := num_remove p i hb; omega
      · have no : (fun j => p j && decide (j ≠ i)) = p := by
          funext j; by_cases eq : j = i
          · subst j; simp [Bool.not_eq_true _ |>.mp hb]
          · simp [eq]
        rw [no] at g; omega
    · omega
  · intro h hy
    by_cases hi : 0 < num p
    · obtain ⟨i,hb⟩ := exists_of_num_pos p hi
      refine ⟨i,(Bool.and_eq_true _ _ |>.mp hb).2,?_⟩
      change num (fun j => p j && decide (j ≠ i)) ≤ valA a x
      have := num_remove p i hb; omega
    · obtain ⟨i,hh⟩ := hy
      refine ⟨i,hh,?_⟩
      exact Nat.le_trans (num_le _ p (fun _ hp => (Bool.and_eq_true _ _ |>.mp hp).1)) (by omega)

def LiteralPO (a b x : Bits m) :=
  ∀ u v : Bits m, (∀ i, ¬ (u i = true ∧ v i = true)) →
    valA a x ≤ valA a u → valB b x ≤ valA b v →
    valA a x = valA a u ∧ valB b x = valA b v

theorem po_iff (a b x : Bits m) :
    LiteralPO a b x ↔ valA a x + valB b x = num (fun i => a i || b i) := by
  constructor
  · intro h
    let y := fun i => a i && (x i || !b i)
    have aa : valA a x ≤ valA a y := by
      apply num_le; intro i; simp only [y]; cases a i <;> cases b i <;> cases x i <;> decide
    have bb : valB b x ≤ valB b y := by
      apply num_le; intro i; simp only [y]; cases a i <;> cases b i <;> cases x i <;> decide
    have sm : valA a y + valB b y = num (fun i => a i || b i) := by
      apply num_add; intro i; cases ha : a i <;> cases hb : b i <;> cases hx : x i <;> simp [y, ha, hb, hx]
    have e := h y (fun i => !y i) (fun i => by simp) aa bb
    change valA a x = valA a y ∧ valB b x = valB b y at e
    omega
  · intro h u v d au bv
    have vv : valA b v ≤ valB b u := by
      apply num_le; intro i hi
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at *
      exact ⟨hi.1,Bool.not_eq_true _ |>.mp (fun w => d i ⟨w,hi.2⟩)⟩
    have := sum_le a b u
    omega

def Exact (f : Rule m) :=
  StrategyProof f ∧ Renaming f ∧ ∀ a b,
    let x := f a b
    let y := fun i => !x i
    LiteralEF1 a x y ∧ LiteralEF1 b y x ∧ LiteralPO a b x

theorem equivalent (f : Rule m) : Exact f ↔ Good f := by
  have rename : Renaming f ↔ Invariant f := by
    simp only [Renaming,Invariant,perm_iff]
  unfold Exact Good
  rw [rename]
  simp only [gap_iff,po_iff]
  apply and_congr Iff.rfl
  exact and_comm

theorem exact_threshold (n : Nat) : (∃ f : Rule n, Exact f) ↔ n ≤ 3 := by
  simp only [equivalent]
  exact threshold n
/-- Even without PO or any fairness at distinct reports, neutrality and
truthfulness cannot guarantee balance on all small equal reports at m ≥ 4. -/
theorem sparse_threshold (n : Nat) :
    (∃ f : Rule n, StrategyProof f ∧ Balanced f ∧ Renaming f) ↔ n ≤ 3 := by
  simp only [Renaming,perm_iff]
  exact weak_threshold n

theorem disparity {n : Nat} (h : 4 ≤ n) (f : Rule n) (sp : StrategyProof f)
    (neutral : Renaming f) :
    ∃ a, 2 ≤ num a ∧ num a ≤ 4 ∧
      (valA a (f a a) + 2 ≤ valB a (f a a) ∨ valB a (f a a) + 2 ≤ valA a (f a a)) := by
  apply Classical.byContradiction
  intro bad
  have bal : Balanced f := by
    intro a lo hi
    have ng : ¬ (valA a (f a a) + 2 ≤ valB a (f a a) ∨
        valB a (f a a) + 2 ≤ valA a (f a a)) := fun k => bad ⟨a, lo, hi, k⟩
    omega
  have := (sparse_threshold n).mp ⟨f,sp,bal,neutral⟩
  omega
end Neutral
#print Neutral.Exact
#print axioms Neutral.exact_threshold
#print axioms Neutral.disparity
