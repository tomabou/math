import Rank2.Internal.Leaves

/-! Compute the residual digraph from the owner vector and run the
two traversals. The common order is kept for later leaf packing. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Frag

abbrev Directed (D : Wire) (m : ℕ) := Both (Intake D m) (Out m)
abbrev Family (m : ℕ) := Both (Out m) (Track m)

variable {m w h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {x : D K} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {p : Priority G} {zero : Fin m} {σ f : Fin m → Fin m} {q : Query D m}

def edgeTest (q : Query D m) (zero i j : Fin m) : Code (Directed D m) Flag :=
  let d : Code (Directed D m) D := .seq .fst .fst
  let pr : Code (Directed D m) (Track m) := .seq (.seq .snd .fst) .snd
  let f : Code (Directed D m) (Track m) := .seq .snd .snd
  let t := f.atIdx i
  let u := f.atIdx j
  both (.flag (decide (i ≠ zero))) (both (.flag (decide (j ≠ zero)))
    (both (.seq (.pair t u) (Bridge.Scene.same m))
      (opposite (ask q d t (.read pr t) (.addr i) (.addr j)))))

def orient (q : Query D m) (zero : Fin m) : Code (Directed D m) (Edges m) :=
  .tab (fun i => .tab (edgeTest q zero i))

theorem Valid.edgeTest (hq : Valid g q x G w h) (p : Priority G)
    (σ f : Fin m → Fin m) (i j : Fin m) :
    Tests g (edgeTest q p.root i j) ((x,adj G),(σ,p.parent),f)
      (graph p f i j) (w+46) (max h 12) := by
  let v : Directed D m K := ((x,adj G),(σ,p.parent),f)
  have hl := Peek.fst (A := Intake D m) (B := Out m) g (x,adj G) ((σ,p.parent),f)
  have hr := Peek.snd (A := Intake D m) (B := Out m) g (x,adj G) ((σ,p.parent),f)
  have hd := hl.left.cost hq.low
  have hp := hr.left.right.cost (low_track g p.parent)
  have hf := hr.right.cost (low_track g f)
  have ht := hf.get i
  have hu := hf.get j
  have he := hq.ask hd (ht.weaken (by decide) le_rfl)
    ((hp.read ht).weaken (by decide) le_rfl)
    ((Cost.addr g (A := Directed D m) v i).weaken (by decide) le_rfl)
    ((Cost.addr g (A := Directed D m) v j).weaken (by decide) le_rfl)
  have hv (a : Fin m) := Tests.make (Cost.flag g (A := Directed D m) v (decide (a ≠ p.root)))
    (decide_eq_true_iff (p := a ≠ p.root))
  have hs := (hv i).both ((hv j).both ((Tests.equal ht hu).both he.opposite))
  exact hs.weaken (by omega) (by omega)

theorem Valid.orient (hq : Valid g q x G w h) (p : Priority G)
    (σ f : Fin m → Fin m) :
    Cost g (orient q p.root) ((x,adj G),(σ,p.parent),f) (Scc.bits (graph p f))
      (m*(m*(w+48)+2)) (max h 12) := by
  have hh := Cost.table (I := Fin m) (B := Mask m) (v := Scc.bits (graph p f))
    (fun i => tab_mask (S := {j | graph p f i j}) (hq.edgeTest p σ f i))
  rw [Fintype.card_fin] at hh
  exact hh

def family (q : Query D m) (zero : Fin m) : Code (Intake D m) (Family m) :=
  .keep (decompose q zero) (.pair .snd (.seq (orient q zero) (Scc.labeler zero)))

def familyW (m w : ℕ) := work m w + (m*(m*(w+48)+2)+Scc.work m)

theorem Valid.family (hq : Valid g q x G w h) (hl : Linked G Set.univ)
    (hz : zero.val = 0) :
    ∃ (p : Priority G), ∃ σ f l, p.root = zero ∧ Ordered p σ ∧ Leaves p f l ∧
      Cost g (family q zero) (x,adj G) (((σ,p.parent),f),l) (familyW m w) (max h 12) := by
  obtain ⟨p,σ,f,hp,hs,hf,hc⟩ := hq.decompose hl hz
  subst zero
  have ht := hq.orient p σ f
  obtain ⟨l,hlabels,hl⟩ := Scc.labeler_ok g (graph p f) p.root
  have ho := Cost.snd (A := Intake D m) (B := Out m) (x,adj G) hc.low
  exact ⟨p,σ,f,l,rfl,hs,⟨hf,hlabels⟩,(hc.keep (ho.pair (ht.seq hl))).weaken
    (by unfold familyW; omega) (by omega)⟩

end Rank2.Internal.Cut

