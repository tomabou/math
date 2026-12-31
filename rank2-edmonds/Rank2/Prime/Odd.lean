import Rank2.Prime.WordBits
import Rank2.Prime.Reduce
import Rank2.Internal.PulseTriangle

/-! The oriented row law is the difference of two first variations, or of two triangle equations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix
variable {p q : Fin m → Fin m}

def Sums (W : Cells m K) (u : Fin m → K) :=
  ∀ ⦃i j⦄, Far W i j → P W j i + R W i j = u i

def Slope (W : Cells m K) (u : Fin m → K) (i j k : Fin m) :=
  (2 * P W i j - u j) * H W i k = (2 * P W i k - u k) * H W i j

def Slopes (W : Cells m K) (u : Fin m → K) :=
  ∀ ⦃i j k⦄, Edge W i j → Edge W i k → Slope W u i j k

theorem slope_far (hw : Standard W) (hs : Sums W u) (e : Edge W i j) (g : Edge W i k)
    (hn : Far W j k) (a : first W j k i = 0) (b : first W k j i = 0) :
    Slope W u i j k := by
  rw [first,hw.swap i j,hw.reverse (hw.back e)] at a
  rw [first,hw.swap i k,hw.reverse (hw.back g)] at b
  rw [Slope,←hs hn,←hs (hw.sym hn)]
  linear_combination a-b

theorem slope_close (hw : Standard W) (e : Edge W i j) (g : Edge W i k)
    (a : Pulse.linear W i j k = H W i j * u k)
    (b : Pulse.linear W i k j = H W i k * u j) : Slope W u i j k := by
  rw [Pulse.linear_swap hw e g,Pulse.correction] at b
  rw [Slope]
  linear_combination b-a

theorem Silent.slopes (h : Silent W (Support.all m)) (hg : Naji.Prime (Edge W))
    (hn : Cut.NoCenter W) (hf : Full W) (hs : Sums W u) : Slopes W u := by
  intro i j k e g
  have hw := h.standard
  by_cases ne : j = k
  · subst k; rfl
  by_cases ee : Edge W j k
  · obtain ⟨a,na,ha⟩ := Pulse.triangle h hf hg (hn k) g ee e
    obtain ⟨b,nb,hb⟩ := Pulse.triangle h hf hg (hn j) e (hw.back ee) g
    exact slope_close hw e g (by rw [ha.fst,hs na]) (by rw [hb.fst,hs nb])
  have f : Far W j k := ⟨ne,not_not.mp ee⟩
  have hd := hf.lock hw f
  exact slope_far hw hs e g f (h.first_zero rfl rfl rfl hd) (h.first_zero rfl rfl rfl hd.symm)

end Rank2.Prime
