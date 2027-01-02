import NR15.Return.Figures
import NR15.Port.Kicked
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Branched.Restitch NR53.Skew
open NR53.Postorder NR53.Postorder.Split NR53.Wedge.Spin.Crop
variable {f g : Refill.File F} {a : Fin m ↪ Fin n} {i j₀ : Fin m}
  {c : Upper (Fin n)} {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {G K : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ : Replace.Packet F}
  {Z : Set (Fin n)} {z : Shelf F}

theorem Last.bounds (w : Last F) : Bound w.t w.u := by
  obtain ⟨n,inst,e,c,r,ρ,π,τ,s,Q,A₀,K,v,g⟩ := w.ready
  exact v.bounds

theorem pay_label (p : 0 < δ) :
    Paid F (fun w : Last F => Mid.Engine.packet w.t w.u)
      (fun w => label w.t w.u) (fun w => toll δ 7 w.t) := by
  let R := fun w : Last F => Mid.Engine.packet w.t w.u
  let T := fun w : Last F => toll δ 7 w.t
  have z := Paid.input (F:=F) (a:=R) (T:=T)
  have j := z.fst.fst.fst.fst
  have u := z.fst.snd.fst
  have s := u.snd.snd.fst.fst
  have e := z.fst.snd.snd.fst.snd
  have q : Paid F R (fun w => order w.t w.u) T :=
    (((s.fst.fst.fst.pair (j.snd.pair j.fst)).pair
      (u.fst.pair (u.fst.snd.fst.pair e))).pair s)
  have r := pay_copy (fun w : Last F => order w.t w.u)
  exact (q.seq (r.mono (fun i => i.bounds.quick.trans (broad i.t 7 p).2.1))).pair
    u.snd.snd.snd


end NR15.Port
