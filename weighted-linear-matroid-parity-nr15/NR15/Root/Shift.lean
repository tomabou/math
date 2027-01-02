import NR15.Root.Rule
import NR53.Flow

/-! A single syntax for a common movement and a special movement
using the actual graph and tree arrays. -/
set_option autoImplicit false
namespace NR15.Root.Rule
open NR53 NR53.Forest Finset Locations Phase
variable {m h : ℕ} {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {w : Mem Bool} {a : Mem ℕ}
  {mass : Fin (count t+1) → ℕ}

def amounts (n : ℕ) (out : Bool × Mem Bool) (f : Mem ℕ) : Mem ℕ :=
  tab 0 n (fun k => if out.2 k then (if out.1 then 1 else f k) else 0)

def step (m : ℕ) (t : TreeData) (w : Mem Bool) (a : Mem ℕ) (h : ℕ) (f : Mem ℕ) :=
  shift m t (graph m t) (amounts (count t+1) (run m t w a h) f)

theorem shift_eq (d : ForSet m t S G) (u : Mem ℕ) :
    readTree m (shift m t (graph m t) u) =
      G.move (readTree m t) (fun k => u k.val) := by
  dsimp only [readTree,shift,move]
  congr 1
  · funext x
    rw [tab_in _ _ x.isLt,d.seat]; rfl
  · funext i
    rw [tab_in _ _ i.isLt,drops,tab_in _ _ i.isLt]
    simp only [graph,totalN,drop,toll,d.branch]
    rfl

theorem step_eq (d : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
    (aok : ∀ k : Fin (count t + 1), a k.val = mass k) (h : ℕ) (f : Mem ℕ) :
    readTree m (step m t w a h f) =
      G.move (readTree m t) (Sites.width G S mass h (fun k =>
        if Sites.common (G.nodes S) S.card then 1 else f k.val)) := by
  dsimp only [step]
  rw [shift_eq d]
  apply congrArg (G.move (readTree m t))
  funext k
  rw [amounts,tab_in _ _ k.isLt,Sites.width]
  obtain ⟨ord,pick⟩ := correct d v aok h
  simp only [ord,pick]

section
variable {I : Type*} {F X : Type} [Field F] [DecidableEq F]
  {m h n : I → ℕ} {t : I → TreeData}
  {w : I → Mem Bool} {a f : I → Mem ℕ} {T : I → ℝ} {input : I → X}
theorem paid_step (q : Square n T) (mx : ∀ i, m i < n i) (ex : ∀ i, (t i).1+1 < n i)
    (pm : Paid F input m T) (pt : Paid F input t T) (pw : Paid F input w T)
    (pa : Paid F input a T) (ph : Paid F input h T) (pf : Paid F input f T) :
    Paid F input (fun i => step (m i) (t i) (w i) (a i) (h i) (f i)) T := by
  have g := (pm.pair pt).seq (paid_graph q mx ex)
  have small (i) : count (t i)+1 < n i := (Nat.succ_le_succ (count_le (t i))).trans_lt (ex i)
  have r := paid q mx ex pm pt pw pa ph
  let Y := ℕ × (Bool × Mem Bool) × Mem ℕ
  have t := Fixed.var (F := F) (X := Y × ℕ)
  have c := t.fst.snd
  have z := (c.fst.snd.get t.snd).branch
    (c.fst.fst.branch (.num 1) (c.snd.get t.snd)) (.num 0)
  have l := (g.fst.pair (r.pair pf)).seq (Fixed.left.payTab (.num 0) z _ q.budget
    (fun i => q.line i (small i).le))
  exact (pm.pair (pt.pair (g.pair l))).seq
    (paid_shift q (fun i => (mx i).le) small (fun i => by have := ex i; omega))
end
end NR15.Root.Rule
