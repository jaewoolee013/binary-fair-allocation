import BinaryFairDivision
import BinaryFair2

/-!
# One specification for the two constructions

We lift the Boolean turn algorithm into the same type as the ordered rule.
In particular Pareto comparisons include allocations that discard some goods.
No property of an external program or of a downloaded table is assumed.
-/

open Classical BinaryFairDivision
namespace M
noncomputable section
variable {m : Nat}

abbrev Bits (m : Nat) := Fin m → Bool
def bits (p : SetOfGoods m) : Bits m := fun i => decide (p i)

@[simp] theorem bits_eq (p : SetOfGoods m) (i : Fin m) : bits p i = true ↔ p i := by
  simp [bits]

theorem num_eq_card {p : Bits m} {q : SetOfGoods m} (h : ∀ i, p i = true ↔ q i) :
    BinaryFair2.num p = card q := by
  apply List.countP_congr
  intro i _
  simpa using h i

def turn (m : Nat) : Rule m := fun a b i =>
  BinaryFair2.rule m true (bits a) (bits b) i = true

theorem turn_value₁ (a b p : SetOfGoods m) :
    BinaryFair2.valA (bits p) (BinaryFair2.rule m true (bits a) (bits b)) =
      value p (turn m a b) := by
  apply num_eq_card
  simp [turn]

theorem turn_value₂ (a b p : SetOfGoods m) :
    BinaryFair2.valB (bits p) (BinaryFair2.rule m true (bits a) (bits b)) =
      value p (other (turn m a b)) := by
  apply num_eq_card
  simp [turn, other]

theorem turn_sum (a b : SetOfGoods m) :
    value a (turn m a b) + value b (other (turn m a b)) =
      card (fun i => a i ∨ b i) := by
  rw [← turn_value₁, ← turn_value₂, BinaryFair2.sum_rule]
  apply num_eq_card
  simp

theorem turn_honest (m : Nat) : Strategyproof (turn m) := by
  constructor
  · intro a a' b
    rw [← turn_value₁, ← turn_value₁]
    exact BinaryFair2.spA true (bits a) (bits a') (bits b)
  · intro a b b'
    rw [← turn_value₂, ← turn_value₂]
    exact BinaryFair2.spB true (bits a) (bits b) (bits b')

theorem turn_no_envy (a b : SetOfGoods m) :
    value a (other (turn m a b)) ≤ value a (turn m a b) := by
  rw [← turn_value₂, ← turn_value₁]
  exact BinaryFair2.starter_envy_free (bits a) (bits b)

theorem turn_second (a b : SetOfGoods m) :
    value b (turn m a b) ≤ value b (other (turn m a b)) + 1 := by
  rw [← turn_value₁, ← turn_value₂]
  simpa [BinaryFair2.valA] using (BinaryFair2.envyB true (bits a) (bits b))

/-- No envy up to one good, stated as in Definition 2, for nonempty bundles. -/
def EF1 (a x y : SetOfGoods m) : Prop :=
  (∃ i, y i) → ∃ i, y i ∧ value a (fun j => y j ∧ j ≠ i) ≤ value a x

theorem ef1 (a x y : SetOfGoods m) (h : value a y ≤ value a x + 1) : EF1 a x y := by
  intro hsome
  rcases ef1_of_bound h with le | h'
  · obtain ⟨i,hi⟩ := hsome
    refine ⟨i,hi,Nat.le_trans ?_ le⟩
    exact card_mono fun _ t => ⟨t.1,t.2.1⟩
  · exact h'

theorem efficient_of_sum (a b x : SetOfGoods m)
    (h : value a x + value b (other x) = card (fun i => a i ∨ b i)) :
    ParetoOptimal a b x (other x) := by
  intro u v d h₁ h₂
  have hu : value a u + value b v ≤ card (fun i => a i ∨ b i) := by
    rw [value_sum a b u v d]
    exact card_mono fun _ t => t.imp And.left And.left
  omega

/-- For two agents the nonsingleton coalition is exactly the grand coalition.
We even disallow a joint lie giving a weak improvement to both and a strict
improvement to one. Individual lies are already handled by Strategyproof. -/
def NoCoalitionGain (f : Rule m) : Prop :=
  Strategyproof f ∧ ∀ a b a' b',
    ¬ (value a (f a b) ≤ value a (f a' b') ∧
       value b (other (f a b)) ≤ value b (other (f a' b')) ∧
      (value a (f a b) < value a (f a' b') ∨
       value b (other (f a b)) < value b (other (f a' b'))))

def Works (f : Rule m) : Prop :=
  Strategyproof f ∧ NoCoalitionGain f ∧
  ∀ a b, let x := f a b
         let y := other x
         Partition x y ∧ ParetoOptimal a b x y ∧ EF1 a x y ∧ EF1 b y x ∧
         value a y ≤ value a x ∧
         value a x + value b y = card (fun i => a i ∨ b i)

theorem certify (f : Rule m)
    (hsp : Strategyproof f)
    (hsum : ∀ a b, value a (f a b) + value b (other (f a b)) =
      card (fun i => a i ∨ b i))
    (he : ∀ a b, value a (other (f a b)) ≤ value a (f a b))
    (he' : ∀ a b, value b (f a b) ≤ value b (other (f a b)) + 1) :
    Works f := by
  refine ⟨hsp, ⟨hsp,?_⟩, ?_⟩
  · intro a b a' b' h
    obtain ⟨h₁,h₂,h₃⟩ := h
    obtain ⟨r,s⟩ := efficient_of_sum _ _ _ (hsum a b) (f a' b') (other (f a' b'))
      (fun _ t => t.2 t.1) h₁ h₂
    omega
  · intro a b
    have env := he a b
    exact ⟨fun i => ⟨Classical.em _,fun t => t.2 t.1⟩, efficient_of_sum _ _ _ (hsum a b),
      ef1 a _ _ (Nat.le.step env), ef1 b _ _ (he' a b), env, hsum a b⟩

/-- The exact same specification, for every natural m, with two witnesses. -/
theorem both (m : Nat) : Works (rule m) ∧ Works (turn m) := by
  constructor
  · apply certify (rule m) (honest m) max_welfare first_envy_free
    intro a b
    have h := (forward m).rev.envy_bound 1 b a
    rw [← second, other_twice] at h
    exact h
  · exact certify (turn m) (turn_honest m) turn_sum turn_no_envy turn_second

end
end M

#print axioms M.both
#print M.Works
#check M.both
