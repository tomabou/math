import NR53.InitLabPeriodChoice
import NR53.OrielAxes
import NR53.FlipNames
import NR53.KiteResolve

/-! The singleton mask is the exact image of the discarded positions under the address table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Mark
open Finset Ordinary Wedge Wedge.Recover Substitute.Pool Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {m n i j r : ℕ} {l v : Answer} {b : Mem Bool} {u : Mem ℕ}
  {e : ↥(chosen r l.2) → Fin n} {x : Fin n}

def units (r : ℕ) (u : Mem ℕ) (l v : Answer) :=
  scatter u (Branched.lost r l v) r

theorem unit_spec (s : ∀ i, u i.val.val = (e i).val) (v : Answer) (x : Fin n) :
    units r u l v x.val = true ↔ x ∈ singles (removed e (chosen r v.2)) := by
  rw [units,scatter_spec,singles_mem,removed_iff]
  have p (b : Answer) : Masks b (chosen 0 b.1) (chosen r b.2) :=
    ⟨fun _ => chosen_iff.symm,fun _ => chosen_iff.symm⟩
  constructor
  · rintro ⟨k,h,d,t⟩
    obtain ⟨w,y⟩ := ((p l).singles (p v) ⟨k,h⟩).mp d
    exact ⟨⟨_,w⟩,y,Fin.ext ((s ⟨_,w⟩).symm.trans t)⟩
  · rintro ⟨i,b,rfl⟩
    exact ⟨i.val.val,i.val.isLt,((p l).singles (p v) i.val).mpr ⟨i.property,b⟩,s i⟩

abbrev Single := ℕ × Mem ℕ × Answer × Answer

theorem paid_units (a : I → Single) (h : Budget T)
    (g : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => units (a i).1 (a i).2.1 (a i).2.2.1 (a i).2.2.2) T := by
  have p := Fixed.var (F:=F) (X:=Single)
  have z := Fixed.var (F:=F) (X:=Single × ℕ)
  have w := z.fst.snd.snd
  have u := p.fst.payTab (.bit false)
    ((w.fst.snd.get z.snd).both (w.snd.snd.get z.snd).neg) a h g
  have i := Paid.input (F:=F) (a:=a) (T:=T)
  exact ((i.snd.fst.pair u).pair i.fst).seq (paid_scatter _ _ _ h g)

end NR53.Branched.Rescan.Period.Mark
