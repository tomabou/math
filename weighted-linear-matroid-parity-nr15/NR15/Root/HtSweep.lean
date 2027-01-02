import NR15.Root.HtEnd

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Guard
open NR15.Control
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {S X Y Z : Type}
  {g h i j m n k d : ℕ} {μ δ σ : ℝ}
variable {t : Stage F} {s s' : S} {p : I → S} {u : I → Stage F}

namespace System
open NR15.Control.Machine (Loc Arg increment fixed_adapt)
variable (a : System F S X) {x : Loc F S}


def sweep (t : Stage F) (s : S) (g : ℕ) :=
  (a.schedule.reach (t,s,g) t.rows).2.1

def tally (t : Stage F) (s : S) (g : ℕ) :=
  1+a.schedule.charge (t,s,g) t.rows

theorem result (v : a.allowed t s g) (p : 0 < g) (q : g ≤ t.rows) :
    ∃ l ds c, a.Chain t s g (a.sweep t s g) l ds c ∧
      a.tally t s g ≤ c + (t.rows:ℝ) + 1 := by
  obtain ⟨y,l,ds,c,r,e,h⟩ := a.finish v p q (Nat.lt_add_of_pos_left (n:=t.rows) p)
  unfold sweep tally;rw [e]
  exact ⟨_,_,_,r,by linarith only [h]⟩

theorem covers (v : a.allowed t s g) (q : g ≤ t.rows) : t.rows+1 ≤ a.tally t s g := by
  rw [tally,add_comm (1:ℝ)]
  exact add_le_add_left (a.schedule.enough (s:=(t,s,g)) ⟨v,q⟩ _) _

theorem paid_sweep {G : I → ℕ}
    (v : ∀ i, a.allowed (u i) (p i) (G i)) (b : ∀ i, 0 < G i) (q : ∀ i, G i ≤ (u i).rows) :
    Paced F (fun i => ((u i).rows,a.code (u i) (p i),G i))
      (fun i => a.code (u i) (a.sweep (u i) (p i) (G i)))
      (fun i => a.tally (u i) (p i) (G i)) (fun i => a.limit (u i)) := by
  let y (i : I) : Loc F S := (u i,p i,G i)
  have ok : ∀ i, a.schedule.ok (y i) := fun i => ⟨v i,q i⟩
  have z := a.schedule.issue (p:=y) ok (u:=fun i => (u i).rows)
    (T:=fun i => a.tally (u i) (p i) (G i)) (Q:=fun i => a.limit (u i)) Paced.input
    Paced.input.fst (fun _ => le_rfl) (fun _ => le_rfl)
  apply z.snd.fst.congr
  intro i
  obtain ⟨w,_,_,_,_,e,_⟩ := a.finish (v i) (b i) (q i)
    (by have := b i; omega : (u i).rows < G i + (u i).rows)
  unfold sweep;dsimp only [y];rw [e];rfl


end System
end Guard
end NR15.Root.High
