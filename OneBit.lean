import NeutralExact

/-!
A stationary rule reading one pair of bits per step with only one bit
of persistent state. Both its output and its next state are arbitrary
functions of those three bits. Initial state fixed independently of reports.
No clock, lookahead, or dependence on the total number of goods.
-/
open BinaryFair2 Neutral
namespace OneBit
structure Machine where
  give : Bool → Bool → Bool → Bool
  next : Bool → Bool → Bool → Bool

namespace Machine
variable (F : Machine) {m : Nat}
def run : (n : Nat) → Bool → Rule n
  | 0, _, _, _ => fun i => i.elim0
  | n+1, s, a, b => Fin.cases (F.give s (a 0) (b 0))
      (run n (F.next s (a 0) (b 0)) (tail a) (tail b))

def push (x : Bool) (a : Bits m) : Bits (m+1) := Fin.cases x a
def nil : Bits 0 := fun i => i.elim0
def one : Bits 1 := push true nil
def w (s : Bool) := F.give s true true
def j (s : Bool) := F.next s true true
def z (s : Bool) := F.next s false false
def part (x : Bool) : Nat := if x then 1 else 0

theorem a_step (s t u v : Bool) (d a b : Bits m) :
    valA (push t d) (F.run (m+1) s (push u a) (push v b)) =
      part (t && F.give s u v) + valA d (F.run m (F.next s u v) a b) := by
  unfold valA; rw [num_succ]; rfl

theorem b_step (s t u v : Bool) (d a b : Bits m) :
    valB (push t d) (F.run (m+1) s (push u a) (push v b)) =
      part (t && !F.give s u v) + valB d (F.run m (F.next s u v) a b) := by
  unfold valB; rw [num_succ]; rfl

theorem a_end (s : Bool) : valA one (F.run 1 s one one) = part (F.w s) := by
  simp only [one,a_step,Bool.true_and]
  change _ + num (m:=0) _ = _
  rw [num_zero]; rfl

theorem b_end (s : Bool) : valB one (F.run 1 s one one) = part (!F.w s) := by
  simp only [one,b_step,Bool.true_and]
  change _ + num (m:=0) _ = _
  rw [num_zero]; rfl

def Tests (s : Bool) := ∀ n, n ≤ 4 → StrategyProof (F.run n s) ∧ Fair (F.run n s)

theorem neq_bool {x y : Bool} (h : x ≠ y) : x = !y := by cases x <;> cases y <;> simp_all

/-- Two consecutive common goods separate the two states. -/
theorem separate (s : Bool) (h : F.Tests s) :
    F.j s = !s ∧ F.w (!s) = !F.w s := by
  have eq := (h 2 (by decide)).2 (push true one) (push true one)
  have ⟨ha,hb,_⟩ := eq
  simp only [a_step,b_step,a_end,b_end,Bool.true_and,← w.eq_def,← j.eq_def] at ha hb
  have diff : F.w (F.j s) = !F.w s := by
    cases a : F.w s <;> cases b : F.w (F.j s) <;> simp [a,b,part] at * <;> omega
  have move : F.j s = !s := by
    have ne : F.j s ≠ s := by intro he; rw [he] at diff; cases e : F.w s <;> simp [e] at diff
    exact neq_bool ne
  exact ⟨move,move ▸ diff⟩

theorem switch (s : Bool) (h : F.Tests s) : ∀ t, F.j t = !t ∧ F.w (!t) = !F.w t := by
  have ⟨a,b⟩ := F.separate s h
  have ⟨ha,hb,_⟩ := (h 4 (by decide)).2 (push true (push true (push true one)))
    (push true (push true (push true one)))
  simp only [a_step,b_step,a_end,b_end,Bool.true_and,← w.eq_def,← j.eq_def,a,b] at ha hb
  have c : F.j (!s) = s := by
    by_cases eq : F.j (!s) = s
    · exact eq
    · have d : F.j (!s) = !s := by exact neq_bool eq
      cases e : F.w s <;> simp [d,b,e,part] at ha hb <;> omega
  intro t
  have ht : t = s ∨ t = !s := by cases t <;> cases s <;> decide
  rcases ht with rfl | rfl
  · exact ⟨a,b⟩
  · simp [b,c]

/-- A good wanted by neither agent cannot change the state. -/
theorem stay (s : Bool) (h : F.Tests s) : ∀ t, F.z t = t := by
  have ⟨a,b⟩ := F.separate s h
  have ⟨ha,hb,_⟩ := (h 3 (by decide)).2 (push true (push false one))
    (push true (push false one))
  simp only [a_step,b_step,a_end,b_end,Bool.true_and,Bool.false_and,← w.eq_def,← j.eq_def,← z.eq_def,a] at ha hb
  have c : F.z (!s) = !s := by
    by_cases eq : F.z (!s) = !s
    · exact eq
    · have d : F.z (!s) = s := by simpa using (neq_bool eq)
      cases e : F.w s <;> simp [d,e,part] at ha hb <;> omega
  have ⟨ga,gb,_⟩ := (h 4 (by decide)).2 (push false (push true (push false one)))
    (push false (push true (push false one)))
  simp only [a_step,b_step,a_end,b_end,Bool.true_and,Bool.false_and,← w.eq_def,← j.eq_def,← z.eq_def] at ga gb
  have k : F.z s = s := by
    by_cases eq : F.z s = s
    · exact eq
    · have d : F.z s = !s := by exact neq_bool eq
      have f := (F.switch s h (!s)).1
      cases e : F.w s <;> simp [d,b,e,f,part] at ga gb <;> omega
  intro t
  have ht : t = s ∨ t = !s := by cases t <;> cases s <;> decide
  rcases ht with rfl | rfl
  · exact k
  · exact c

theorem sp_tail (s : Bool) (h : StrategyProof (F.run (m+1) s)) :
    StrategyProof (F.run m (F.j s)) := by
  constructor
  · intro a d b
    have g := h.1 (push true a) (push true d) (push true b)
    rw [a_step,a_step] at g
    exact Nat.le_of_add_le_add_left g
  · intro a b d
    have g := h.2 (push true a) (push true b) (push true d)
    rw [b_step,b_step] at g
    exact Nat.le_of_add_le_add_left g

theorem sp2 (s : Bool) (h : F.Tests s) (t : Bool) : StrategyProof (F.run 2 t) := by
  have ht : t = s ∨ t = !s := by cases t <;> cases s <;> decide
  rcases ht with rfl | rfl
  · exact (h 2 (by decide)).1
  · rw [← (F.separate s h).1]
    exact F.sp_tail s (h 3 (by decide)).1

theorem sole (s : Bool) (h : F.Tests s) (t : Bool) :
    F.give t true false = true ∧ F.give t false true = false := by
  let empty : Bits 1 := push false nil
  have a : valA one (F.run 1 t one empty) + valB empty (F.run 1 t one empty) = 1 ∧
           valA empty (F.run 1 t empty one) + valB one (F.run 1 t empty one) = 1 := by
    have ht : t = s ∨ t = !s := by cases t <;> cases s <;> decide
    rcases ht with rfl | rfl
    · exact ⟨((h 1 (by decide)).2 one empty).2.2, ((h 1 (by decide)).2 empty one).2.2⟩
    · have l := ((h 2 (by decide)).2 (push true one) (push true empty)).2.2
      have r := ((h 2 (by decide)).2 (push true empty) (push true one)).2.2
      rw [a_step,b_step] at l r
      rw [← (F.separate s h).1]
      change _ = 2 at l r
      unfold j
      cases e : F.give s true true <;> simp [e,part] at l r <;> omega
  have q : ∀ (u v : Bool), valA (push u nil) (F.run 1 t (push u nil) (push v nil)) +
      valB (push v nil) (F.run 1 t (push u nil) (push v nil)) =
      part (u && F.give t u v) + part (v && !F.give t u v) := by
    intro u v
    rw [a_step,b_step]
    simp [valA, valB, num_zero]
  unfold one empty at a
  rw [q,q] at a
  cases e : F.give t true false <;> cases d : F.give t false true <;>
    simp [e,d,part] at *

/-- SP in both directions forces the same next common winner if flipping
one bit does not change the current recipient. -/
theorem flatA (s : Bool) (h : F.Tests s) (t b : Bool)
    (eq : F.give t false b = F.give t true b) :
    F.w (F.next t false b) = F.w (F.next t true b) := by
  have sp := (F.sp2 s h t).1
  have l := sp (push true one) (push false one) (push b one)
  have r := sp (push false one) (push true one) (push b one)
  simp only [a_step,a_end,eq,Nat.add_le_add_iff_left] at l r
  cases e : F.w (F.next t false b) <;> cases d : F.w (F.next t true b) <;> simp [e,d,part] at *

theorem flatB (s : Bool) (h : F.Tests s) (t a : Bool)
    (eq : F.give t a false = F.give t a true) :
    F.w (F.next t a false) = F.w (F.next t a true) := by
  have sp := (F.sp2 s h t).2
  have l := sp (push a one) (push true one) (push false one)
  have r := sp (push a one) (push false one) (push true one)
  simp only [b_step,b_end,eq,Nat.add_le_add_iff_left] at l r
  cases e : F.w (F.next t a false) <;> cases d : F.w (F.next t a true) <;> simp [e,d,part] at *

theorem forced (s : Bool) (h : F.Tests s) (t a b : Bool) :
    F.give t a b = (if F.w t then a else !b) ∧
    F.w (F.next t a b) = !F.give t a b := by
  have ⟨p,q⟩ := F.sole s h t
  have k : F.w (F.next t true true) = !F.w t := by
    change F.w (F.j t) = _
    rw [(F.switch s h t).1,(F.switch s h t).2]
  have l : F.w (F.next t false false) = F.w t := congrArg F.w (F.stay s h t)
  have w0 : F.give t true true = F.w t := rfl
  have fa0 := F.flatA s h t false
  have fa1 := F.flatA s h t true
  have fb0 := F.flatB s h t false
  have fb1 := F.flatB s h t true
  cases fw : F.w t <;> cases z0 : F.give t false false <;> cases a <;> cases b <;>
    simp_all only [Bool.not_true,Bool.not_false,Bool.false_eq_true,
      Bool.true_eq_false,ite_true,ite_false,true_implies,false_implies,and_self] <;> grind

theorem unique (s : Bool) (h : F.Tests s) (n : Nat) (t : Bool) :
    F.run n t = rule n (F.w t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    funext a b
    have g := F.forced s h t (a 0) (b 0)
    rw [run, rule, ih, g.2, g.1]
    unfold tail
    cases F.w t <;> cases a 0 <;> cases b 0 <;> rfl

def Original (f : Rule m) : Prop :=
  StrategyProof f ∧ ∀ a b,
    let x := f a b
    let y := fun i => !x i
    LiteralEF1 a x y ∧ LiteralEF1 b y x ∧ LiteralPO a b x

theorem original_iff (f : Rule m) : Original f ↔ StrategyProof f ∧ Fair f := by
  simp only [Original,gap_iff,po_iff]
  rfl

theorem finite_test (s : Bool) :
    (∀ n, n ≤ 4 → Original (F.run n s)) ↔
      (∀ n t, F.run n t = rule n (F.w t)) := by
  constructor
  · intro ht
    exact F.unique s (fun n le => (original_iff _).mp (ht n le))
  · intro he n _
    rw [he, original_iff]
    let t := F.w s
    refine ⟨(rule_works n t).2, ?_⟩
    intro a b
    have u := envyA t a b
    have v := envyB t a b
    refine ⟨?_,?_,sum_rule t a b⟩
    · exact Nat.le_trans u (Nat.add_le_add_left (by split <;> decide) _)
    · exact Nat.le_trans v (Nat.add_le_add_left (by split <;> decide) _)

theorem classification (s : Bool) :
    (∀ n, Original (F.run n s)) ↔ (∀ n t, F.run n t = rule n (F.w t)) := by
  constructor
  · intro h; exact (F.finite_test s).mp (fun n _ => h n)
  · intro he n
    rw [he, original_iff]
    refine ⟨(rule_works n _).2,?_⟩
    intro a b
    have u := envyA (F.w s) a b
    have v := envyB (F.w s) a b
    refine ⟨?_,?_,sum_rule _ a b⟩
    · exact Nat.le_trans u (Nat.add_le_add_left (by split <;> decide) _)
    · exact Nat.le_trans v (Nat.add_le_add_left (by split <;> decide) _)

end Machine
end OneBit
#print axioms OneBit.Machine.finite_test
#print axioms OneBit.Machine.classification
