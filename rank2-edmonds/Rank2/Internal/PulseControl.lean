import Rank2.Internal.PulseRates

/-! A missing pair among the neighbors fixes the common factor of motion. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean feedback Silent Locked)
open Transfer Pencil Bridge
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G F' G' : Frames m K} {f : Fin m → Row K}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {M D E T : Mat2 K}
open Rank2.Prime (Full Half Balanced Positive Ray Ext inc ind point AM At Taylor)
variable {L : Type} [Field L] {D : Cells m L} {g : K →+* L}
variable {r : Fin m → K} {v : K}

def Open (W : Cells m K) (k : Fin m) :=
  ∃ i j, Edge W i k ∧ Edge W j k ∧ Far W i j

def Closed (W : Cells m K) (k : Fin m) :=
  ∀ ⦃i j⦄, Edge W i k → Edge W j k → i ≠ j → Edge W i j

theorem not_open (h : ¬Open W k) : Closed W k := by
  intro i j e f hn h'
  exact h ⟨i,j,e,f,hn,h'⟩

theorem near_product (hw : Standard W) (hm : Model W Z k s u) (hr : Rates W Z r v)
    (e : Edge W i k) : r i * r k * v = u * c W k s ^ 2 := by
  apply mul_right_cancel₀ e
  rw [←hr.edge e,hit hm,center hw e,mul_assoc u]

theorem near_equal (hw : Standard W) (hm : Model W Z k s u) (hr : Rates W Z r v)
    (e : Edge W i k) (f : Edge W j k) : r i = r j := by
  apply mul_right_cancel₀ (hr.pos k)
  apply mul_right_cancel₀ hr.nz
  rw [near_product hw hm hr e,near_product hw hm hr f]

theorem near_rate (hw : Silent W (Support.all m)) (hz : Standard Z)
    (hf : Full W) (hm : Model W Z k s u) (hr : Rates W Z r v)
    (h : Open W k) (e : Edge W i k) : r i = 1 := by
  obtain ⟨l,j,a,b,g⟩ := h
  have hd : Locked W l j := hw.standard.locked_iff.mpr (.inl (hf g))
  have hh := hm.near hw a b hd
  rw [clean_eq hz,hr.far g] at hh
  rw [near_equal hw.standard hm hr e a]
  apply mul_right_cancel₀ (hf g)
  rw [hh,one_mul]

theorem common_rate (hw : Silent W (Support.all m)) (hz : Standard Z)
    (hf : Full W) (hm : Model W Z k s u) (hr : Rates W Z r v)
    (h : Open W k) (e : Edge W i k) (hn : Far W k l) :
    v = u * (A W k s l * B W k s l) := by
  have hh := hm.outgoing hw.standard (hw.standard.noEdge hn.2)
  rw [clean_eq hz,hr.far hn] at hh
  have he : r k * (A W k s l * B W k s l) = c W k s ^ 2 := by
    apply mul_right_cancel₀ (hf hn)
    rw [mul_right_comm]
    exact hh
  have hh' := near_product hw.standard hm hr e
  rw [near_rate hw hz hf hm hr h e,one_mul,←he] at hh'
  apply mul_left_cancel₀ (hr.pos k)
  rw [hh',mul_left_comm]

theorem common (hw : Silent W (Support.all m)) (hz : Standard Z)
    (hf : Full W) (hm : Model W Z k s u) (hr : Rates W Z r v)
    (h : Open W k) (e : Edge W i k) (f : Edge W j k) (g : Edge W i j) (hn : Far W k l) :
    value W k s i j = A W k s l * B W k s l * H W i j := by
  apply mul_left_cancel₀ hm.nz
  rw [←hit hm,hr.edge g,near_rate hw hz hf hm hr h e,
    near_rate hw hz hf hm hr h f,one_mul,one_mul,
    common_rate hw hz hf hm hr h e hn,mul_assoc]

theorem proportional (hw : Standard W) (hm : Model W Z k s u) (hr : Rates W Z r v)
    {p q} (e : Edge W i k) (f : Edge W j k) (g : Edge W i j)
    (e' : Edge W p k) (f' : Edge W q k) (g' : Edge W p q) :
    value W k s i j * H W p q = value W k s p q * H W i j := by
  apply mul_left_cancel₀ hm.nz
  rw [←mul_assoc,←mul_assoc,←hit hm,←hit hm,hr.edge g,hr.edge g',
    near_equal hw hm hr e e',near_equal hw hm hr f f',mul_right_comm]

theorem sample_rates (hw : Silent W (Support.all m)) (hf : Full W)
    (hp : Naji.Prime (Edge W)) {Z : Cells m (Ext K)} (h : Sample W Z k) :
    ∃ r c, Rates (lift (inc K) W) Z r c := by
  obtain ⟨he,hf'⟩ := h.keeps.full h.silent.standard hf
  exact rates (lift_silent (inc K) hw) h.silent ((lift_full _ _).mpr hf) hf'
    (by rw [lift_edge,he]) (by rw [lift_edge]; exact hp)

end Rank2.Internal.Pulse
