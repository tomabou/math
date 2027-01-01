import FastLDMI.Audit.Mass.Domain
import FastLDMI.Global.Raw.Storage

/-! # Replaying the access proof with the domains of each command retained -/

open Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Global
noncomputable section
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3100

variable {t m i n u p α β γ : ℕ} {I K X : Type}
    {E : Engine t m I K X} {C : Dynamic.Cache t m X}
    {x : Node t m X} [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

theorem access (w : E.Access A b C u α) :
    (pin E C).Access A b C u α where
  det := pin_deterministic w.det
  reset h a b c := by
    obtain ⟨v,p,r,j,l⟩ := w.reset (restore_norm h) a b c
    exact ⟨v,p,⟨r,.quiet rfl⟩,j,l⟩
  watch h a b c d e := by
    obtain ⟨v,p,r,j,l⟩ := w.watch (restore_norm h) a b c d e
    exact ⟨v,p,⟨r,.watch (restore_norm h) a b c d e⟩,j,l⟩
  release h a b := by
    obtain ⟨v,p,r,j,l⟩ := w.release (restore_norm h) a b
    exact ⟨v,p,⟨r,.release (restore_norm h) a b⟩,j,l⟩
  batch h a b c d e := by
    obtain ⟨v,p,r,j,l⟩ := w.batch (restore_norm h) a b c d e
    exact ⟨v,p,⟨r,.batch (restore_norm h) a b c d e⟩,j,l⟩
  consume h a b c := by
    obtain ⟨v,p,r,j,l⟩ := w.consume (restore_norm h) a b c
    exact ⟨v,p,⟨r,.consume (restore_norm h) a b c⟩,j,l⟩
  sizes h a b c d := by
    obtain ⟨v,p,r,j,l⟩ := w.sizes (restore_norm h) a b c d
    exact ⟨v,p,⟨r,.quiet rfl⟩,j,l⟩
  prepare h a b c d e f := by
    obtain ⟨v,p,r,j,l⟩ := w.prepare (restore_norm h) a b c d e f
    exact ⟨v,p,⟨r,.prepare (restore_norm h) a b c d e f⟩,j,l⟩
  ask h a b c d := by
    obtain ⟨v,p,r,j,l⟩ := w.ask (restore h) a b c d
    exact ⟨v,p,⟨r,.quiet rfl⟩,j,l⟩
  raise h a b c d e := by
    obtain ⟨v,p,r,j,l⟩ := w.raise (restore h) a b c d e
    exact ⟨v,p,⟨r,.raise (restore h) a b c d e⟩,j,l⟩
  align h a b := by
    obtain ⟨v,p,r,j,l⟩ := w.align (restore h) a b
    exact ⟨v,p,⟨r,.quiet rfl⟩,j,l⟩
  individual h a b c d := by
    obtain ⟨v,p,r,j,l⟩ := w.individual (restore h) a b c d
    exact ⟨v,p,⟨r,.quiet rfl⟩,j,l⟩
  advance h a b c d e := by
    obtain ⟨v,p,r,j,l⟩ := w.advance (restore h) a b c d e
    exact ⟨v,p,⟨r,.advance (restore h) a b c d e⟩,j,l⟩
  maximum h a b := by
    obtain ⟨v,p,r,j,l⟩ := w.maximum (restore h) a b
    exact ⟨v,p,⟨r,.maximum (restore h) a b⟩,j,l⟩
  normalize h a b := by
    obtain ⟨v,p,r,j,l⟩ := w.normalize (restore h) a b
    exact ⟨v,p,⟨r,.quiet rfl⟩,j,l⟩


variable {Z : ChartEngine m i K X} {R : StorageOps m i K X}
    {P : Dynamic.Cache (width m i) m X}

theorem licensed (w : R.Licensed Z P u α p β γ) :
    R.Licensed (pin Z P) P u α p β γ where
  det := w.det
  engine := pin_deterministic w.engine
  dimensions := by
    obtain ⟨a,b,c,d,e,f,g,h⟩ := w.dimensions
    exact ⟨a,b,c,d,e,f,g,h⟩
  mount := by
    intro B b F g cert ok
    obtain ⟨x,t,view,good,clr,zero,calls⟩ := w.mount cert ok
    exact ⟨x,t,view,good,clr,zero,access calls⟩
  forest := fun d => w.forest ⟨restore_norm d.normal,d.done,d.marks,d.minimum⟩
  read := fun d => w.read ⟨restore_norm d.normal,d.done,d.marks,d.minimum⟩

theorem unpin (E : Engine t m I K X) (C : Dynamic.Cache t m X) :
    Raw.Maps (Raw.restrict (pin E C)) E id (Raw.Guard (pin E C)) where
  call a := ⟨a.1.1,a.2⟩
  live _ := rfl
  answer _ := rfl
  sizes _ := rfl
  data := rfl
  n := rfl
  cut := rfl

theorem mounts (R : StorageOps m i K X) (Z : ChartEngine m i K X)
    (P : Dynamic.Cache (width m i) m X) :
    Raw.Mounts R R (pin Z P) Z id :=
  ⟨unpin Z P,id,id,id⟩


end
end FastLDMI.Audit.Mass
