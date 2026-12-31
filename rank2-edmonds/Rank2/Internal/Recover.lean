import Rank2.Internal.Short

/-! Reload the shifted raw matrix once and use the short window.
The addresses used here may be produced dynamically. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal

theorem Cost.pull {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {A B D : Wire}
    {X : A K} {Y : B K} {Z : D K} {u : Code A B} {v : Code B D} {w h : ℕ}
    (hv : Cost g v Y Z w h) (hu : Peek g u X Y) :
    Cost g (.seq u v) X Z w h :=
  ⟨(Code.seq_meets hu hv.run).weaken (by simp) (by simp),hv.low⟩

namespace Short
open Pencil Transfer Surface Bundle Rank2.Internal.Star

abbrev Context (D : Wire) (m : ℕ) := Both D (Both (Layout m) (Face m))

variable {m d h b w j k L : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {a : Left m K} {C R : Mid m K} {e : Right m K} {z : Fin d → K}
    {u v : Fin m → K} {s : Support m} {τ : Fin k → Fin m}
    {D : Wire} {X : D K} {P : Code D (Point m)} {I : Code D (Instance m)}
    {σ : Fin k → SiteAddr D m} {Z : Code D (Point d)} {E : Kit d m L} {F : Fee}

def recover (E : Kit d m L) (I : Code D (Instance m)) (P : Code D (Point m))
    (σ : Fin k → SiteAddr D m) (Z : Code D (Point d)) (hd : 6 ≤ d) : Code D (Point m) :=
  .keep (.pair (Read.layout m) (.seq (.pair I P) (Dense.loaded E.square E.invert)))
    (obtainPoint (.seq .fst P) (.seq .snd .snd) (.seq .snd .fst)
      (fun i => .seq .fst (σ i)) (.seq .fst Z) hd)

def recoverW (m k : ℕ) (F : Fee) := m*8+Dense.pointW m F.square F.invert+cost m k

def sizeH (b : ℕ) (F : Fee) := max b (Dense.pointH F.N F.G F.U b)
def recoverH (b k : ℕ) (F : Fee) := insistH (sizeH b F) k

theorem recover_ok [Nonempty (Fin k)] (he : E.Valid F)
    (hr : Resolves C (scales u) R)
    (hp : Cost g P X u 0 h) (hi : Cost g I X (a,C,e) 0 h)
    (hs : Addresses g σ X τ) (hz : Cost g Z X z 0 h) (hd : 6 ≤ d)
    (hinj : Function.Injective z) (hh : 2 ≤ h) (hc : Covers τ s)
    (hv : a*R*e = 0 → ¬Vanishes (moveL C R a) (advance C R) (moveR C R e) s 0) :
    Yields g (recover E I P σ Z hd) X (Witness a C e) (recoverW m k F) (recoverH h k F) := by
  have ho := Dense.loaded_ok he.square he.invert
    (by rw [Read.ax_card]; exact he.rows) (a := a) (B := C) (b := e) (h := h)
    hi.low.1 hi.low.2.1 hi.low.2.2 hp.low hh hr
  have ht := (Read.layout_cost g X m).pair ((hi.pair hp).seq ho)
  have hu := Peek.fst (A := D) (B := Both (Layout m) (Face m)) g X (vector,point a C R e)
  have hx := Peek.snd (A := D) (B := Both (Layout m) (Face m)) g X (vector,point a C R e)
  have hy := obtain_ok hr ((hp.pull hu).weaken le_rfl (show h ≤ sizeH h F from le_max_left ..))
    (hx.right.cost (ho.low.mono (le_max_right ..)))
    (hx.left.cost (h := 0) (fun _ _ => trivial)) (fun i => (hs i).pull hu)
    ((hz.pull hu).weaken le_rfl (le_max_left ..)) hd hinj hc hv
  exact (Yields.keep ht hy).weaken (by unfold recoverW; omega)
    (by unfold recoverH insistH sizeH; omega)

end Short
end Rank2.Internal
