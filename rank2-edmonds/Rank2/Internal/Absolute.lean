import Rank2.Internal.Launch
import Rank2.Internal.Lead

/-! Combining the displacement from alignment and the short closing
phase. The bound on the returned coordinates no longer involves the
height of the original nonzero witness. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Surface Transfer Pencil Polynomial
open Forest (Tree)

variable {m d k : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {h c N w H l t u G U : ℕ} {z : Fin d → K}
    {a : Left m K} {B S W : Mid m K} {b : Right m K} {v : Fin m → K}
    {T : Tree (Support.all m)}
    {F : Book.Rebuild m k} {q : Storage.Avoid d m} {P : ℕ[X]}
    {f : Dense.Product m} {e : Dense.Inverter m}

def addPoints (m : ℕ) : Code (Both (Point m) (Point m)) (Point m) :=
  .tab fun i => .add (.atIdx .fst i) (.atIdx .snd i)

def closing (hd : Scene.trials m ≤ d) : Code (Clue d m) (Point m) :=
  .seq (.pair (.seq .snd .fst)
    (.seq (.pair .fst (.seq .snd .snd)) (Scene.close hd))) (addPoints m)

def absolute (F : Book.Rebuild m k) (q : Storage.Avoid d m) (hk : 0 < k)
    (f : Dense.Product m) (e : Dense.Inverter m) (r₀ : Fin m)
    (hd : Scene.trials m ≤ d) : Code (Storage.Lead d m) (Point m) :=
  .seq (Storage.run F q hk f e r₀) (closing hd)

def closingW (m : ℕ) := Scene.closeW m + m*7
def closingH (m c h : ℕ) :=
  let H := max (c+2) h
  (c+2) + max H (Scene.closeH m c H) + 3

def absoluteW (m k l w t u : ℕ) := Storage.runW m k l w t u + closingW m

def absoluteH (P : ℕ[X]) (m k c h N H G U : ℕ) :=
  let j := Storage.runH P m k c h N H G U
  max j (closingH m c j)

theorem addPoints_ok {x y : Fin m → K}
    (hx : Stage.Bounded g c x) (hy : Stage.Bounded g h y) :
    Cost g (addPoints m) (x,y) (x+y) (m*7) (c+h+3) := by
  have hu := Cost.fst (B := Point m) (D := Point m) (g := g) (h := c) (y := x) hx y
  have hv := Cost.snd (A := Point m) (B := Point m) (g := g) (h := h) (y := y) x hy
  have hh := Cost.table (p := fun i => Code.add
    (Code.atIdx (Code.fst : Code (Both (Point m) (Point m)) _) i) (Code.atIdx Code.snd i))
    (v := x+y) (fun i => (hu.get i).add (hv.get i))
  rw [Fintype.card_fin] at hh
  exact hh

theorem closing_ok {y : Clue d m K}
    (hz : Stage.Alphabet g c z) (hy : Low g h (Clue d m) y)
    (hf : Found g c z T B b y) (hd : Scene.trials m ≤ d) :
    ∃ x, Cost g (closing hd) y x (closingW m) (closingH m c h) ∧
      Stage.Bounded g (4*c+20) x ∧ Answer T B b x := by
  obtain ⟨u,S,M,r,i,j,rfl,hu,hr,hm,hb,hs,hn⟩ := hf
  let H := max (c+2) h
  let Y : Clue d m K := (config z T.parent,u,M,r,i,j)
  have hM : Small g H M := fun p q => Nat.le_trans (hy.2.2.1 p q) (le_max_right _ _)
  have ha := (Peek.fst (A := Config d m)
    (B := Both (Point m) (Both (Face m) (Slots m))) g Y.1 Y.2).cost
    (h := H) ((config_low hz T.parent).mono (le_max_of_le_left (by omega)))
  have hp := Peek.snd (A := Config d m)
    (B := Both (Point m) (Both (Face m) (Slots m))) g Y.1 Y.2
  have hx := hp.left.cost (h := c+2) hu
  have ht := hp.right.cost (h := H) ⟨hM,trivial,trivial,trivial⟩
  have hl := (ha.pair ht).weaken le_rfl (max_le le_rfl (le_refl H))
  obtain ⟨e,he,hl',ha'⟩ := Scene.close_ok hz (le_max_left _ h) hM hs hn hd
  have hv := hl.seq he
  have he' := (hx.pair hv).seq (addPoints_ok hu hv.low)
  rw [hm,hb] at ha'
  refine ⟨_,he'.weaken (by unfold closingW; omega)
    (by unfold closingH; dsimp only; unfold H; omega),?_,
    ha'.prepend (fun _ hi => by cases hi) hr⟩
  intro p
  exact (height_op .add (hu p) (hl' p)).trans (by unfold Scene.span; omega)

theorem absolute_ok (hf : MM.Valid f t G) (he : Elim.Gauss e u (4*N) U)
    (hi : m*2+1 ≤ N) (ha : Small g h a) (hB : Small g h B) (hb : Small g h b)
    (hc : c+2 ≤ h) (hv : Stage.Bounded g h v)
    (hz : Stage.Alphabet g c z) (hs : Safe T B b)
    (heq : a = T.predicted B b) (hw : Witness a B b v)
    (hF : MM.Valid F w H) (hq : Fast.Avoids q l P)
    (hk : k*2 ≤ N) (hk' : 0 < k) (r₀ : Fin m) (hd : Scene.trials m ≤ d) :
    ∃ x, Cost g (absolute F q hk' f e r₀ hd) ((z,T.parent,a,B,b),v) x
      (absoluteW m k l w t u) (absoluteH P m k c h N H G U) ∧
      Stage.Bounded g (4*c+20) x ∧ Answer T B b x := by
  obtain ⟨y,hy,hf'⟩ := Storage.run_ok hf he hi ha hB hb hc hv hz hs heq hw hF hq hk hk' r₀
  obtain ⟨x,hx,hu,he⟩ := closing_ok hz hy.low hf' hd
  exact ⟨x,hy.seq hx,hu,he⟩

end Rank2.Internal.Bridge
