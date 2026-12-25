import BinaryFair2
import Std

/-!
Utility invariance threshold for two binary agents. Stats are the sizes
of A, B and their intersection. At fixed m these determine all four
multiplicities of ordered pairs of bits. "Invariant" refers to OWN
UTILITIES, not to the identity of the recipients of individual goods.
-/
open BinaryFair2
namespace Neutral
abbrev Bits (m : Nat) := Fin m → Bool
variable {m : Nat}

def stats (a b : Bits m) := (num a, num b, valA a b)

def Invariant (f : Rule m) : Prop :=
  ∀ a b c d, stats a b = stats c d →
    valA a (f a b) = valA c (f c d) ∧ valB b (f a b) = valB d (f c d)

def Fair (f : Rule m) : Prop :=
  ∀ a b, let x := f a b
         valB a x ≤ valA a x + 1 ∧ valA b x ≤ valB b x + 1 ∧
         valA a x + valB b x = num (fun i => a i || b i)

def Good (f : Rule m) := StrategyProof f ∧ Fair f ∧ Invariant f

def Possible (m : Nat) := ∃ f : Rule m, Good f

/-- This hypothesis tests fairness only on identical reports involving
2, 3, or 4 liked items. No efficiency or off-diagonal fairness. -/
def Balanced (f : Rule m) : Prop :=
  ∀ a, 2 ≤ num a → num a ≤ 4 →
    valB a (f a a) ≤ valA a (f a a) + 1 ∧ valA a (f a a) ≤ valB a (f a a) + 1

def Weak (f : Rule m) := StrategyProof f ∧ Balanced f ∧ Invariant f
def Feasible (m : Nat) := ∃ f : Rule m, Weak f

theorem relax (h : Possible m) : Feasible m := by
  obtain ⟨f,hsp,hf,hi⟩ := h
  exact ⟨f,hsp,fun a _ _ => ⟨(hf a a).1,(hf a a).2.1⟩,hi⟩

def pad (a : Bits m) : Bits (m+1) := Fin.cases false a
def tail (x : Bits (m+1)) : Bits m := fun i => x i.succ

@[simp] theorem num_pad (a : Bits m) : num (pad a) = num a := by
  rw [num_succ]; exact Nat.zero_add _
@[simp] theorem v_pad (a : Bits m) (x : Bits (m+1)) :
    valA (pad a) x = valA a (tail x) := by
  unfold valA; rw [num_succ]; exact Nat.zero_add _
@[simp] theorem w_pad (a : Bits m) (x : Bits (m+1)) :
    valB (pad a) x = valB a (tail x) := by
  unfold valB; rw [num_succ]; exact Nat.zero_add _
@[simp] theorem pad_union (a b : Bits m) :
    num (fun i => pad a i || pad b i) = num (fun i => a i || b i) := by
  rw [num_succ]; exact Nat.zero_add _
@[simp] theorem pad_stats (a b : Bits m) : stats (pad a) (pad b) = stats a b := by
  simp only [stats, num_pad, v_pad]; rfl

theorem drop (h : Possible (m+1)) : Possible m := by
  obtain ⟨f, ⟨spA,spB⟩, fair, inv⟩ := h
  refine ⟨fun a b => tail (f (pad a) (pad b)), ⟨?_,?_⟩,?_,?_⟩
  · intro a a' b
    simpa only [v_pad] using spA (pad a) (pad a') (pad b)
  · intro a b b'
    simpa only [w_pad] using spB (pad a) (pad b) (pad b')
  · intro a b
    simpa only [v_pad,w_pad,pad_union] using fair (pad a) (pad b)
  · intro a b c d he
    simpa only [v_pad,w_pad] using inv (pad a) (pad b) (pad c) (pad d)
      (by simpa only [pad_stats] using he)

theorem restrict {n : Nat} (h : Possible n) (le : m ≤ n) : Possible m := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (drop h)

theorem dropWeak (h : Feasible (m+1)) : Feasible m := by
  obtain ⟨f, ⟨spA,spB⟩, fair, inv⟩ := h
  refine ⟨fun a b => tail (f (pad a) (pad b)), ⟨?_,?_⟩,?_,?_⟩
  · intro a a' b
    simpa only [v_pad] using spA (pad a) (pad a') (pad b)
  · intro a b b'
    simpa only [w_pad] using spB (pad a) (pad b) (pad b')
  · intro a lo hi
    simpa only [v_pad,w_pad] using fair (pad a) (by simpa using lo) (by simpa using hi)
  · intro a b c d he
    simpa only [v_pad,w_pad] using inv (pad a) (pad b) (pad c) (pad d)
      (by simpa only [pad_stats] using he)

theorem restrictWeak {n : Nat} (h : Feasible n) (le : m ≤ n) : Feasible m := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (dropWeak h)

theorem split (a x : Bits m) : valA a x + valB a x = num a := by
  apply num_add
  intro i; cases a i <;> cases x i <;> rfl

theorem agree (a : Bits m) {f : Rule m} (h : Balanced f) (lo : 2 ≤ num a) (hi : num a ≤ 4) :
    valA a (f a a) + valB a (f a a) = num a ∧
    valA a (f a a) ≤ valB a (f a a) + 1 ∧ valB a (f a a) ≤ valA a (f a a) + 1 :=
  ⟨split _ _,(h a lo hi).2,(h a lo hi).1⟩

/-- If at (R,R) the first agent gets two desired goods, use the two
actually received goods as a new type and transport its guarantee. -/
theorem forceA {f : Rule m} (h : Weak f) (r c t : Bits m)
    (hr : valA r (f r r) = 2) (hc : num c = 2) (ht : num t = num r)
    (sub : ∀ i, c i = true → t i = true) :
    valB t (f c c) + 2 ≤ num t := by
  let u : Bits m := fun i => r i && f r r i
  have nu : num u = 2 := hr
  have iur : valA u r = num u := by
    unfold valA; congr 1; funext i; simp [u, Bool.and_comm, Bool.and_left_comm]
  have ict : valA c t = num c := by
    unfold valA; congr 1; funext i
    cases h0 : c i with
    | false => rfl
    | true => simp [sub i h0]
  have eq : stats u r = stats c t := by simp only [stats, iur, ict, nu, hc, ht]
  have g : valA u (f r r) = 2 := by
    rw [← nu]; unfold valA; congr 1; funext i; simp [u]
  have le := h.1.1 u r r
  rw [(h.2.2 u r c t eq).1,g] at le
  have lt := h.1.2 c t c
  have un : (fun i => c i || t i) = t := by
    funext i; cases h0 : c i with
    | false => rfl
    | true => simp [sub i h0]
  have sm := sum_le c t (f c t)
  rw [un] at sm
  omega

theorem forceB {f : Rule m} (h : Weak f) (r c t : Bits m)
    (hr : valB r (f r r) = 2) (hc : num c = 2) (ht : num t = num r)
    (sub : ∀ i, c i = true → t i = true) :
    valA t (f c c) + 2 ≤ num t := by
  let u : Bits m := fun i => r i && !f r r i
  have nu : num u = 2 := hr
  have iru : valA r u = num u := by
    unfold valA; congr 1; funext i; simp [u]
  have itc : valA t c = num c := by
    unfold valA; congr 1; funext i
    cases h0 : c i with
    | false => simp
    | true => simp [sub i h0]
  have eq : stats r u = stats t c := by simp only [stats, iru, itc, nu, hc, ht]
  have g : valB u (f r r) = 2 := by
    rw [← nu]; unfold valB; congr 1; funext i; simp [u]
  have le := h.1.2 r u r
  rw [(h.2.2 r u t c eq).2,g] at le
  have lt := h.1.1 t c c
  have un : (fun i => t i || c i) = t := by
    funext i; cases h0 : c i with
    | false => simp
    | true => simp [sub i h0]
  have sm := sum_le t c (f t c)
  rw [un] at sm
  omega

def c4 : Bits 4 := fun i => decide (i.val < 2)
def s4 : Bits 4 := fun i => decide (i.val < 3)
def t4 : Bits 4 := fun i => decide (i.val ≠ 2)
def u4 : Bits 4 := fun _ => true

theorem balance (x : Bits 4) :
    valA s4 x + valA t4 x = valA c4 x + valA u4 x ∧
    valB s4 x + valB t4 x = valB c4 x + valB u4 x := by
  constructor <;> first | unfold valA | unfold valB
  all_goals
    simp only [num_succ,num_zero,Fin.val_zero,Fin.val_succ,c4,s4,t4,u4]
    simp <;> omega

theorem noFour : ¬ Feasible 4 := by
  rintro ⟨f,h⟩
  have cc : num c4 = 2 := by decide
  have ss : num s4 = 3 := by decide
  have tt : num t4 = 3 := by decide
  have uu : num u4 = 4 := by decide
  have cs : ∀ i, c4 i = true → s4 i = true := by decide
  have ct : ∀ i, c4 i = true → t4 i = true := by decide
  have cu : ∀ i, c4 i = true → u4 i = true := by decide
  have ac := agree c4 h.2.1 (by omega) (by omega)
  have au := agree u4 h.2.1 (by omega) (by omega)
  have as' := agree s4 h.2.1 (by omega) (by omega)
  have fu := forceA h u4 c4 u4 (by omega) cc rfl cu
  have gu := forceB h u4 c4 u4 (by omega) cc rfl cu
  have all := split u4 (f c4 c4)
  have eq := balance (f c4 c4)
  by_cases aa : valA s4 (f s4 s4) = 2
  · have fs := forceA h s4 c4 s4 aa cc rfl cs
    have ft := forceA h s4 c4 t4 aa cc (tt.trans ss.symm) ct
    omega
  · have bb : valB s4 (f s4 s4) = 2 := by omega
    have gs := forceB h s4 c4 s4 bb cc rfl cs
    have gt := forceB h s4 c4 t4 bb cc (tt.trans ss.symm) ct
    omega

/- A concrete 3-good witness. Row = first type, column = second,
entry = first bundle. Bit i means good i. No external oracle. -/
def table : Array (Array Nat) := #[
  #[0,0,0,0,0,0,0,0],
  #[1,1,1,1,1,1,1,1],
  #[2,2,2,2,2,2,2,2],
  #[3,6,5,5,3,3,3,3],
  #[4,4,4,4,4,4,4,4],
  #[5,6,5,5,3,3,5,5],
  #[6,6,5,6,3,6,3,6],
  #[7,6,5,5,3,3,3,3]]

def idx (a : Bits 3) := (if a 0 then 1 else 0) +
  (if a 1 then 2 else 0) + (if a 2 then 4 else 0)
def mask (i : Nat) : Bits 3 := fun j => i.testBit j.val
def witness : Rule 3 := fun a b => mask ((table[idx a]?.getD #[])[idx b]?.getD 0)
def unpack (k : Fin 8) := mask k.val

theorem cover (a : Bits 3) : ∃ i, a = unpack i := by
  have e : ∀ u v w : Bool, ∃ i, (unpack i 0, unpack i 1, unpack i 2) = (u,v,w) := by decide
  obtain ⟨i,h⟩ := e (a 0) (a 1) (a 2)
  simp only [Prod.mk.injEq] at h
  refine ⟨i,?_⟩
  funext j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with h0|h1|h2
  · exact h0 ▸ h.1.symm
  · exact h1 ▸ h.2.1.symm
  · exact h2 ▸ h.2.2.symm

def scores (a b : Bits 3) :=
  (valA a (witness a b),valB b (witness a b))
def target : Nat × Nat × Nat → Nat × Nat
  | (a,b,c) =>
    let v := if a ≤ 1 then a
      else if a = 2 then (if b = c ∧ 0 < b then 1 else 2)
      else if b = 0 then 3 else 2
    (v,a+b-c-v)

set_option maxHeartbeats 5000000 in
theorem check3 : ∀ i j k : Fin 8, let a := unpack i
                                    let b := unpack j
                                    let d := unpack k
                                    valA a (witness d b) ≤ valA a (witness a b) ∧
                                    valB b (witness a d) ≤ valB b (witness a b) := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem checkFair : ∀ i j : Fin 8, let a := unpack i
                                   let b := unpack j
                                   let x := witness a b
                                   valB a x ≤ valA a x + 1 ∧ valA b x ≤ valB b x + 1 ∧
                                   valA a x + valB b x = num (fun k => a k || b k) ∧
                                   scores a b = target (stats a b) := by
  decide +kernel

theorem three : Possible 3 := by
  refine ⟨witness,⟨?_,?_⟩,?_,?_⟩
  · intro a d b
    obtain ⟨i,rfl⟩ := cover a
    obtain ⟨j,rfl⟩ := cover b
    obtain ⟨k,rfl⟩ := cover d
    exact (check3 i j k).1
  · intro a b d
    obtain ⟨i,rfl⟩ := cover a
    obtain ⟨j,rfl⟩ := cover b
    obtain ⟨k,rfl⟩ := cover d
    exact (check3 i j k).2
  · intro a b
    obtain ⟨i,rfl⟩ := cover a
    obtain ⟨j,rfl⟩ := cover b
    obtain ⟨x,y,z,_⟩ := checkFair i j
    exact ⟨x,y,z⟩
  · intro a b c d h
    obtain ⟨i,rfl⟩ := cover a
    obtain ⟨j,rfl⟩ := cover b
    obtain ⟨k,rfl⟩ := cover c
    obtain ⟨l,rfl⟩ := cover d
    have eq := (checkFair i j).2.2.2.trans ((congrArg target h).trans (checkFair k l).2.2.2.symm)
    exact Prod.mk.inj eq

theorem weak_threshold (n : Nat) : Feasible n ↔ n ≤ 3 :=
  ⟨fun h => by
    by_cases lo : n ≤ 3
    · exact lo
    · exact False.elim (noFour (restrictWeak h (by omega))),
    fun lo => relax (restrict three lo)⟩

theorem threshold (n : Nat) : Possible n ↔ n ≤ 3 :=
  ⟨fun h => (weak_threshold n).mp (relax h), restrict three⟩
end Neutral
#print axioms Neutral.threshold
