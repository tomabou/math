import NR15.Flag.PulseHeavy
import NR15.Flag.PulsePale
/-! A face groups the address table and semantic ledger at a
specific place, with a shift for common prices along its path. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Pulse
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands
open NR15.Tier.Fold NR15.Root NR15.Flag.Ordered NR15.Flag.Ordered.Retire
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m : ℕ} {K L : Type} [DecidableEq L]
    {x : Cabinet F} {Y : Publication F N L}
    {τ : Reprice.Task K N} {f : L → K} {B : Finset L}

structure Face (F : Type) [Field F] (N : ℕ) (L : Type) where
  level : ℕ
  axis : Fin N
  data : Ledger F N L
  table : Bundle.Packet
  shift : ℤ

namespace Face
def support (x : Cabinet F) (τ : Reprice.Task K N) (f : L → K)
    (B : Finset L) (a : Face F N L) :=
  portion x τ f B a.level a.axis

def spot (x : Cabinet F) (Y : Publication F N L) (τ : Reprice.Task K N) (f : L → K)
    (B : Finset L) (a : Face F N L) (u : Beacon) :=
  ∃ w : Witness Y x τ f B a.level a.axis, beacon x a.shift a.data a.table w = u

structure Safe (x : Cabinet F) (Y : Publication F N L) (τ : Reprice.Task K N) (f : L → K)
    (a b : Face F N L) (d : Event F) : Prop where
  nested : ∀ B, support x τ f B a ⊆ support x τ f B b
  active : ∀ B, (support x τ f B a).Nonempty →
    ∀ u v, spot x Y τ f B a u → spot x Y τ f B b v →
      Advances d u v (#(support x τ f B b) - #(support x τ f B a))

variable {p : Level.Sound N x} {z : Slot x} {a b c : Face F N L}
    {V : Mem (Event F)}

def Double (x : Cabinet F) (Y : Publication F N L) (τ : Reprice.Task K N) (f : L → K)
    (z : Slot x) (a c : Face F N L) (V : Mem (Event F)) :=
  ∃ b, Safe x Y τ f a b (V 0) ∧
    if top z < bot z then Safe x Y τ f b c (V 1) else b = c

def Awake (x : Cabinet F) (Y : Publication F N L) (τ : Reprice.Task K N) (f : L → K)
    (B : Finset L) := ∀ g i, (portion x τ f B g i).Nonempty →
      Nonempty (Witness Y x τ f B g i)

theorem present (t : Awake x Y τ f B) (a : Face F N L)
    (h : (support x τ f B a).Nonempty) :
    ∃ u, spot x Y τ f B a u := by
  obtain ⟨l⟩ := t _ _ h
  exact ⟨_,l,rfl⟩

theorem Double.bridge (e : Double x Y τ f z a c V) (t : Awake x Y τ f B)
    (h : (support x τ f B a).Nonempty)
    {u v : Beacon} (y : spot x Y τ f B a u) (w : spot x Y τ f B c v) :
    Ridge.Bridge V z u v (#(support x τ f B c)-#(support x τ f B a)) := by
  obtain ⟨b,g,j⟩ := e
  unfold Ridge.Bridge
  split
  next d =>
    rw [ite_eq_left d] at j
    have l := h.mono (g.nested B)
    obtain ⟨s,r⟩ := present t b l
    refine ⟨s,_,_,g.active B h u s y r,j.active B l s v r w,?_⟩
    have := card_le_card (j.nested B)
    have := card_le_card (g.nested B)
    omega
  next d =>
    rw [ite_eq_right d] at j
    subst b
    exact g.active B h _ _ y w

end Face
end NR15.Flag.Aux.Pulse

