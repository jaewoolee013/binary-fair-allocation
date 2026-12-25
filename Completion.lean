import OneBit
open BinaryFair2 Neutral OneBit.Machine

/-!
Wang and Wei, arXiv:2505.24321v2, Algorithm 2, specialized to two
additive binary agents. With two entries in the queue its head is one bit.
The first positive reporter receives the item and moves to the back.
Without any positive report there is no winner and no change of queue.
True denotes the first agent. The optional output models discarding.
-/
namespace Completion
def pick (t a b : Bool) : Option Bool :=
  if (if t then a else b) then some t
  else if (if t then b else a) then some (!t)
  else none
def advance (t a b : Bool) : Bool :=
  match pick t a b with
  | none => t
  | some w => !w

def ww : (m : Nat) → Bool → Bits m → Bits m → Fin m → Option Bool
  | 0,_,_,_ => fun i => i.elim0
  | n+1,t,a,b => Fin.cases (pick t (a 0) (b 0))
    (ww n (advance t (a 0) (b 0)) (tail a) (tail b))

def yieldTo (t a b : Bool) : Bool := (pick t a b).getD (!t)

theorem formula (t a b : Bool) :
    yieldTo t a b = (if (if t then a else b) then t else !t) ∧
    advance t a b = (if (if t then a else b) then !t else t) := by
  cases t <;> cases a <;> cases b <;> decide

theorem comparison (n : Nat) (t : Bool) (a b : Bits n) (i : Fin n) :
    ww n t a b i = if a i || b i then some (rule n t a b i) else none := by
  induction n generalizing t with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [ww,rule]
      simp only [Fin.cases_zero]
      cases t <;> cases a 0 <;> cases b 0 <;> rfl
    | succ i =>
      rw [ww,rule]
      simp only [Fin.cases_succ]
      rw [ih,(formula _ _ _).2]
      rfl

/-- Arbitrary state space (e.g. all finite histories). Only the current
reports and already accumulated information can affect the current decision.
The same protocol, with the same initial state, is used at every horizon. -/
structure Protocol (σ : Type) where
  out : σ → Bool → Bool → Bool
  move : σ → Bool → Bool → σ

namespace Protocol
variable {σ : Type} (F : Protocol σ)
def run : (m : Nat) → σ → Rule m
  | 0,_,_,_ => fun i => i.elim0
  | n+1,s,a,b => Fin.cases (F.out s (a 0) (b 0))
    (run n (F.move s (a 0) (b 0)) (tail a) (tail b))

def Extends (s : σ) (t : Bool) :=
  ∀ n (a b : Bits n) (i : Fin n) (w : Bool), ww n t a b i = some w → F.run n s a b i = w

def Honest (s : σ) := ∀ n, StrategyProof (F.run n s)

theorem honestNext (s : σ) (sp : F.Honest s) (x y : Bool) : F.Honest (F.move s x y) := by
  intro n
  constructor
  · intro a r b
    have h := (sp (n+1)).1 (push x a) (push x r) (push y b)
    unfold valA at h
    rw [num_succ,num_succ (fun i => push x a i && F.run (n+1) s (push x a) (push y b) i)] at h
    exact Nat.le_of_add_le_add_left h
  · intro a b r
    have h := (sp (n+1)).2 (push x a) (push y b) (push y r)
    unfold valB at h
    rw [num_succ,num_succ (fun i => push y b i && !F.run (n+1) s (push x a) (push y b) i)] at h
    exact Nat.le_of_add_le_add_left h

theorem extendsNext (s : σ) (t : Bool) (h : F.Extends s t) (x y : Bool) :
    F.Extends (F.move s x y) (advance t x y) := by
  intro n a b i w hw
  exact h (n+1) (push x a) (push y b) i.succ w hw

theorem agree (s : σ) (t : Bool) (h : F.Extends s t) (x y w : Bool)
    (he : pick t x y = some w) : F.out s x y = w :=
  h 1 (push x nil) (push y nil) 0 w he

theorem scoreA (s : σ) (x y : Bool) :
    valA (push true one) (F.run 2 s (push x one) (push y one)) =
    part (F.out s x y) + part (F.out (F.move s x y) true true) := by
  unfold valA
  rw [num_succ,num_succ,num_zero]
  rfl

theorem scoreB (s : σ) (x y : Bool) :
    valB (push true one) (F.run 2 s (push x one) (push y one)) =
    part (!F.out s x y) + part (!F.out (F.move s x y) true true) := by
  unfold valB
  rw [num_succ,num_succ,num_zero]
  rfl

/-- Testing one future common good after a zero report forces the recipient. -/
theorem unclaimed (s : σ) (t : Bool) (h : F.Extends s t) (sp : F.Honest s) :
    F.out s false false = !t := by
  cases t with
  | true =>
    have u := (sp 2).1 (push true one) (push false one) (push false one)
    have v := F.agree s true h true false true rfl
    have x := F.agree _ _ (F.extendsNext s true h false false) true true true rfl
    have y := F.agree _ _ (F.extendsNext s true h true false) true true false rfl
    rw [scoreA,scoreA,x,y,v] at u
    cases e : F.out s false false <;> simp [e,part] at *
  | false =>
    have u := (sp 2).2 (push false one) (push true one) (push false one)
    have v := F.agree s false h false true false rfl
    have x := F.agree _ _ (F.extendsNext s false h false false) true true false rfl
    have y := F.agree _ _ (F.extendsNext s false h false true) true true true rfl
    rw [scoreB,scoreB,x,y,v] at u
    cases e : F.out s false false <;> simp [e,part] at *

theorem local_out (s : σ) (t : Bool) (h : F.Extends s t) (sp : F.Honest s) (x y : Bool) :
    F.out s x y = yieldTo t x y := by
  cases x <;> cases y
  · rw [F.unclaimed s t h sp]; cases t <;> rfl
  all_goals
    cases t <;> apply F.agree _ _ h <;> rfl

theorem uniqueExt (s : σ) (t : Bool) (h : F.Extends s t) (sp : F.Honest s) (n : Nat) :
    F.run n s = rule n t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    funext a b
    rw [run,rule,ih _ _ (F.extendsNext s t h (a 0) (b 0)) (F.honestNext s sp (a 0) (b 0)),
        F.local_out s t h sp,(formula _ _ _).1,(formula _ _ _).2]
    rfl

theorem characterization (s : σ) (t : Bool) :
    F.Extends s t ∧ F.Honest s ↔ ∀ n, F.run n s = rule n t := by
  constructor
  · rintro ⟨h,sp⟩
    exact F.uniqueExt s t h sp
  · intro g
    constructor
    · intro n a b i w hh
      rw [comparison] at hh
      split at hh
      · rw [g]; exact Option.some.inj hh
      · contradiction
    · intro n; rw [g]; exact (rule_works n t).2
end Protocol
end Completion
#print axioms Completion.comparison
#print axioms Completion.Protocol.characterization
