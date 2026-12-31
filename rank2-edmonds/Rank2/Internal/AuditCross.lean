import Rank2.Internal.AuditSpan

/-! A linear scan of a sparse certificate supplies a crossing edge
for two presented disjoint masks. It handles both directed and
undirected certificates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Grow
open Expose.Play Internal Internal.Cut

abbrev CutInput (m : ℕ) := Both (Track m) (Both (Cut.Mask m) (Cut.Mask m))
abbrev Pair (m : ℕ) := Both (AddrV m) (AddrV m)

variable {m w : ℕ} {A B X : Set (Fin m)} {p : Parent m}
    {u v x y r o : Fin m} {b : Bool}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def mark (p : Parent m) (A B : Set (Fin m)) : CutInput m K := (p,included A,included B)

def outward (p : Parent m) (A B : Set (Fin m)) (i : Fin m) := p i ∈ A ∧ i ∈ B

def usable (p : Parent m) (A B : Set (Fin m)) (b : Bool) (i : Fin m) :=
  outward p A B i ∨ b = true ∧ outward p B A i

def cutEdge (p : Parent m) (A B : Set (Fin m)) (b : Bool) (u v : Fin m) :=
  u ∈ A ∧ v ∈ B ∧ (Graph (arcs p) u v ∨ b = true ∧ Graph (arcs p) v u)

theorem cutEdge.usable {p : Parent m} (h : cutEdge p A B b u v) :
    ∃ i, Grow.usable p A B b i := by
  obtain ⟨ha,hb,he⟩ := h
  rcases he with e|⟨hf,e⟩
  · exact ⟨v,.inl ⟨((arc_iff ..).mp e).1.symm ▸ ha,hb⟩⟩
  exact ⟨u,.inr ⟨hf,((arc_iff ..).mp e).1.symm ▸ hb,ha⟩⟩

def test {D : Wire} (p : Code D (Track m)) (A B : Code D (Cut.Mask m))
    (i : Code D (AddrV m)) : Code D Flag := Frag.both (.read A (.read p i)) (.read B i)

theorem test_ok {D : Wire} {t : D K} {P : Code D (Track m)}
    {U V : Code D (Cut.Mask m)} {I : Code D (AddrV m)}
    (hp : Cost g P t p 0 0) (ha : Cost g U t (included A) 0 0)
    (hb : Cost g V t (included B) 0 0) (hi : Cost g I t x w 0) :
    Tests g (test P U V I) t (outward p A B x) (2*w+5) 0 :=
  ((read_mask ha (hp.read hi)).both (read_mask hb hi)).weaken (by omega) le_rfl

def probe (b : Bool) (i : Fin m) : Code (CutInput m) Flag :=
  let A : Code (CutInput m) (Cut.Mask m) := .seq .snd .fst
  let B : Code (CutInput m) (Cut.Mask m) := .seq .snd .snd
  Frag.either (test .fst A B (.addr i)) (Frag.both (.flag b) (test .fst B A (.addr i)))

theorem probe_ok (g : Gauge K) (p : Parent m) (A B : Set (Fin m)) (b : Bool) (i : Fin m) :
    Tests g (probe b i) (mark p A B) (usable p A B b i) 19 0 := by
  have hp := Cost.fst (D := Both (Cut.Mask m) (Cut.Mask m)) (low_track g p) (included A,included B)
  have h := Peek.snd (A := Track m) (B := Both (Cut.Mask m) (Cut.Mask m)) g p
    (included A,included B)
  have ha := h.left.cost (low_mask g A)
  have hb := h.right.cost (low_mask g B)
  have hi := Cost.addr g (A := CutInput m) (mark p A B) i
  have ht := Tests.make (Cost.flag g (A := CutInput m) (mark p A B) b) Iff.rfl
  exact (test_ok hp ha hb hi).either (ht.both (test_ok hp hb ha hi))

def ends (m : ℕ) : Code (Both (CutInput m) (Scc.Best m)) (Pair m) :=
  let P : Code (Both (CutInput m) (Scc.Best m)) (Track m) := .seq .fst .fst
  let A : Code (Both (CutInput m) (Scc.Best m)) (Cut.Mask m) := .seq (.seq .fst .snd) .fst
  let B : Code (Both (CutInput m) (Scc.Best m)) (Cut.Mask m) := .seq (.seq .fst .snd) .snd
  let i : Code (Both (CutInput m) (Scc.Best m)) (AddrV m) := .seq .snd .snd
  .cond (test P A B i) (.pair (P.read i) i) (.pair i (P.read i))

theorem ends_ok (g : Gauge K) (hd : Disjoint A B) (hi : usable p A B b x) :
    ∃ u v, cutEdge p A B b u v ∧ Cost g (ends m) (mark p A B,true,x) (u,v) 7 0 := by
  have h := Peek.fst (A := CutInput m) (B := Scc.Best m) g (mark p A B) (true,x)
  have hp := h.left.cost (low_track g p)
  have ha := h.right.left.cost (low_mask g A)
  have hb := h.right.right.cost (low_mask g B)
  have hx := (Peek.snd (A := CutInput m) (B := Scc.Best m) g (mark p A B)
    (true,x)).right.cost (h := 0) trivial
  have ht := test_ok hp ha hb hx
  by_cases hu : outward p A B x
  · have he : p x ≠ x := fun e => Set.disjoint_left.mp hd (e ▸ hu.1) hu.2
    exact ⟨p x,x,⟨hu.1,hu.2,.inl ((arc_iff ..).mpr ⟨rfl,he⟩)⟩,ht.pos hu ((hp.read hx).pair hx)⟩
  obtain ⟨h',hv⟩ := hi.resolve_left hu
  have he : p x ≠ x := fun e => Set.disjoint_left.mp hd hv.2 (e ▸ hv.1)
  exact ⟨x,p x,⟨hv.2,hv.1,.inr ⟨h',(arc_iff ..).mpr ⟨rfl,he⟩⟩⟩,ht.neg hu (hx.pair (hp.read hx))⟩

def find (o : Fin m) (b : Bool) := (choose o (probe b)).keep (ends m)

theorem find_ok (g : Gauge K) (o : Fin m) (hd : Disjoint A B) (he : cutEdge p A B b u v) :
    ∃ i j, cutEdge p A B b i j ∧ Cost g (find o b) (mark p A B) (i,j) (20*m+9) 0 := by
  obtain ⟨d,x,hx,hc⟩ := choose_ok o (probe_ok g p A B b)
  cases d
  · obtain ⟨i,hi⟩ := he.usable
    exact (hx.2 rfl i hi).elim
  obtain ⟨i,j,ht,hv⟩ := ends_ok g hd (hx.1 rfl)
  exact ⟨i,j,ht,(hc.keep hv).weaken (by omega) le_rfl⟩

theorem find_directed (g : Gauge K) (o : Fin m) (hr : Reaches X A (Graph (arcs p)))
    (hb : B ⊆ X) (ha : A ⊆ B) (hne : B ≠ X) :
    ∃ i ∈ B, ∃ j ∈ X \ B, (i,j) ∈ arcs p ∧
      Cost g (find o false) (mark p B (X \ B)) (i,j) (20*m+9) 0 := by
  obtain ⟨u,hu,v,hv,he⟩ := hr B hb ha hne
  obtain ⟨i,j,⟨hi,hj,h⟩,hc⟩ := find_ok (p := p) (b := false) (u := u) (v := v)
    g o (Set.disjoint_left.mpr (fun _ t (f : _ ∈ X \ B) => f.2 t)) ⟨hu,hv,.inl he⟩
  exact ⟨i,hi,j,hj,h.resolve_right (by simp),hc⟩

theorem find_undirected (g : Gauge K) (o : Fin m) (hr : Star.Spread (Graph (links p)) X)
    (hb : B ⊆ X) (ha : B.Nonempty) (hne : B ≠ X) :
    ∃ i ∈ B, ∃ j ∈ X \ B, (i,j) ∈ links p ∧
      Cost g (find o true) (mark p B (X \ B)) (i,j) (20*m+9) 0 := by
  obtain ⟨u,hu,v,hv,he⟩ := hr.edge hb ha hne
  have hh := (links_iff ..).mp he
  obtain ⟨i,j,⟨hi,hj,h⟩,hc⟩ := find_ok (p := p) (b := true) (u := u) (v := v)
    g o (Set.disjoint_left.mpr (fun _ t (f : _ ∈ X \ B) => f.2 t))
    ⟨hu,hv,hh.imp_right (fun e => ⟨rfl,e⟩)⟩
  exact ⟨i,hi,j,hj,(links_iff ..).mpr (h.imp_right And.right),hc⟩

end Rank2.Audit.Grow
