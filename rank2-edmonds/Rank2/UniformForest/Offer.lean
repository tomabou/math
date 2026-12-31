import Rank2.UniformForest.Pattern
import Rank2.UniformForest.Prepare
import Rank2.UniformForest.Before

/-! The two orientation tests for a pending edge. Only genuine
component roots run the arithmetic. The new selector takes the
physical stamp table and the actual reader. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok filling put fill_same)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N c : ℕ}
    {A : Wire} {x : A K} {y : Storage A K}
    {I J : Type} {view : α → I} {i : I} {f : Select A I}
    {v : Run α}

open Circuit
variable {d : Sheet m} {e : Notes m p} {Y : Memory m p} {S : Y.Stamps}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

namespace Reader

@[macro_inline] def check (r : Reader q c b) (i j : Fin m) :
    EC (Draft.edgeTest q i j) c 0 :=
  nonzero (r.sum (Circuit.edge Board.live i j)) (by have := r.room;omega)

@[macro_inline] def link (r : Reader q c b) (i j : Fin m) :
    EC (bothTrue (Draft.edgeTest q i j) (Draft.edgeTest q j i)) c 0 := by
  have hc : 0 < c := by have := r.room;omega
  exact EC.cond (r.check i j) (fun _ => r.check j i) (fun _ => EC.flag false hc) hc

/-- Reserve a constant for generation of the two fixed four-term
expressions, each of weight at most 108. -/
@[macro_inline] def offer (r : Reader q c b) (v : Option (Fin m × Fin m))
    (h : K → ℕ) (y : Storage A K) : Run Bool :=
  match v with
  | none => .step false 40
  | some (i,j) =>
    let t := (r.link i j).run h y
    ⟨t.val,t.work+8+16384+16384,t.peak⟩

theorem offer_same (r : Reader q c b) (v : Option (Fin m × Fin m))
    (h g : K → ℕ) (y : Storage A K) :
    Online.Same (r.offer v h y) (r.offer v g y) := by
  rcases v with _|⟨i,j⟩
  · exact ⟨rfl,rfl⟩
  have he := (r.link i j).same h g y
  simp only [offer,Online.Same,he.1,he.2,and_self]

theorem offered (r : Reader q c b) (hx : Rep N A y x) (i : Y.nodes) :
    let t := r.offer (S i).edge h y
    Names N c 2 h (Draft.check q S i) x t.val t := by
  dsimp only [Draft.check]
  rcases ho : (S i).edge with _|⟨a,d⟩
  · exact Names.label false (by change 40 ≤ 16384;decide) rfl (by decide)
  have he := (r.link a d).ok h hx
  have hc : 0+1 ≤ c := by have := r.room;omega
  obtain ⟨w,ht,hw⟩ := Names.branch (l:=true) (r:=false) he hc
  refine ⟨w,?_,(hw.charge (le_rfl (a:=16384))).charge le_rfl⟩
  rw [show ∀ b : Bool, (if b then true else false) = b from by decide] at ht
  exact ht

@[macro_inline] def joins (r : Reader q c b) (d : Sheet m) (e : Notes m p) :
    Marks.Pattern A m Bool where
  step h y v :=
    if (d.read v).owner == some v then r.offer (e.get v).edge h y else .step false 40
  same := by
    intro K _ _ h g y v
    split
    · exact r.offer_same _ h g y
    exact ⟨rfl,rfl⟩

noncomputable def positions (Y : Memory m p) : Y.nodes ↪ Fin m :=
  ⟨atRoot Y,distinct_roots Y⟩

theorem serves (r : Reader q c b) (hu : Describes d Y) (hs : Coded S e) :
    (r.joins d e).Serves (positions Y) (Draft.check q S) c 2 := by
  intro K _ _ N h x y hx
  constructor
  · intro i
    have he : (d.read (atRoot Y i)).owner = some (atRoot Y i) :=
      hu.name i _ (Y.forest.tree i).mem
    simp only [joins,positions,Function.Embedding.coeFn_mk,he,beq_self_eq_true,ite_true,
      (hs i).fields.2]
    exact r.offered hx i
  intro v hv
  have he : (d.read v).owner ≠ some v := by
    intro h
    obtain ⟨i,_,rfl⟩ := hu.owner_exists h
    exact hv ⟨i,rfl⟩
  simp only [joins,beq_iff_eq,he,ite_false]
  exact ⟨by decide,rfl⟩

@[macro_inline] def collected (r : Reader q c b) (d : Sheet m) (e : Notes m p)
    (hu : Describes d Y) (hs : Coded S e) :
    Marks (Draft.joins q S) (fun v : Bits m => fun i => v.get (atRoot Y i)) c (m*3+1) :=
  (r.joins d e).sweep (r.serves hu hs)

end Reader
end Rank2.UniformForest
