import OneBit
open Neutral BinaryFair2 OneBit OneBit.Machine

namespace Audit
/- An irreversible switch. Before A's first request, use A's priority.
After it, use B's priority forever, even when B receives a good. -/
def bad : Machine where
  give t a b := if t then a && !b else a
  next t a _ := t || a

def test (m : Nat) := bad.run m false

set_option maxHeartbeats 5000000 in
theorem allThree : ∀ i j k : Fin 8, let a := unpack i
                                     let b := unpack j
                                     let r := unpack k
                                     let x := test 3 a b
                                     valA a (test 3 r b) ≤ valA a x ∧
                                     valB b (test 3 a r) ≤ valB b x ∧
                                     valB a x ≤ valA a x + 1 ∧ valA b x ≤ valB b x + 1 ∧
                                     valA a x + valB b x = num (fun u => a u || b u) := by
  decide +kernel

theorem pass : StrategyProof (test 3) ∧ Fair (test 3) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a r b
    obtain ⟨i,rfl⟩ := cover a
    obtain ⟨j,rfl⟩ := cover b
    obtain ⟨k,rfl⟩ := cover r
    exact (allThree i j k).1
  · intro a b r
    obtain ⟨i,rfl⟩ := cover a
    obtain ⟨j,rfl⟩ := cover b
    obtain ⟨k,rfl⟩ := cover r
    exact (allThree i j k).2.1
  · intro a b
    obtain ⟨i,rfl⟩ := cover a
    obtain ⟨j,rfl⟩ := cover b
    exact (allThree i j 0).2.2

theorem smaller {m : Nat} (h : StrategyProof (test (m+1)) ∧ Fair (test (m+1))) :
    StrategyProof (test m) ∧ Fair (test m) := by
  have ext (a b : Bits m) : tail (test (m+1) (pad a) (pad b)) = test m a b := by
    funext i
    rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a c b
    simpa only [v_pad, ext] using h.1.1 (pad a) (pad c) (pad b)
  · intro a b c
    simpa only [w_pad, ext] using h.1.2 (pad a) (pad b) (pad c)
  · intro a b
    simpa only [v_pad,w_pad,ext,pad_union] using h.2 (pad a) (pad b)

theorem passesSmall (m : Nat) (h : m ≤ 3) : Original (test m) := by
  rw [original_iff]
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact smaller (smaller (smaller pass))
  · exact smaller (smaller pass)
  · exact smaller pass
  · exact pass

theorem failsFour : ¬ Original (test 4) := by
  intro h
  let a : Bits 4 := fun _ => true
  have ha : valA a (test 4 a a) = 1 := by unfold a; decide
  have hb : valB a (test 4 a a) = 3 := by unfold a; decide
  have g := (((original_iff _).mp h).2 a a).1
  omega

/-- The exact cutoff for testing all stationary one-bit machines. -/
theorem cutoff (k : Nat) :
    (∀ (F : Machine) (s : Bool), (∀ n, n ≤ k → Original (F.run n s)) →
      ∀ n, Original (F.run n s)) ↔ 4 ≤ k := by
  constructor
  · intro h
    by_cases hk : 4 ≤ k
    · exact hk
    · exact False.elim (failsFour (h bad false (fun n le => passesSmall n (by omega)) 4))
  · intro hk F s h
    exact (F.classification s).mpr ((F.finite_test s).mp (fun n le => h n (by omega)))
end Audit
#print axioms Audit.cutoff
#print Audit.cutoff
