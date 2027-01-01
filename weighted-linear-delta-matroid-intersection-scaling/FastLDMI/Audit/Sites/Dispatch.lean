import FastLDMI.Audit.Sites.Dune
import FastLDMI.Audit.Sites.Line
import FastLDMI.Dale.Main

/-!
These are the two *call sites* in Dale.method, selected by the
already computed flag. In either case a finite tagged execution
supplies the exact receipt used by the caller.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq K]
    {C : Crag.Context U V K} {p : V} {X : Label V K} {r : List V}
    {q : V → V} {Q : V → ℤ} {P : List (Site V K)} {b : Finset V}

def Large (d : Axis V) (C : Crag.Context U V K) (q : V → V) (p : V)
    (r : List V) (k : ℕ) (X : Label V K) : Prop :=
  ∃ N xs o n, BeginRows d k C.arms r C.hub q C.form X.site p C.star C.dummy C.mate N xs o n ∧
    Dune.plant d k (Many.Extended.machine d k) (Many.Extended.serves d k).det
      (C.arms,r,C.hub,q,C.form,X.site,p,C.star,C.dummy,C.mate) =
      Pulse.invoke ⟨(blocks N,xs.toFinset,o),n⟩

def Small (d : Axis V) (C : Crag.Context U V K) (q : V → V)
    (k : ℕ) (X : Label V K) : Prop :=
  ∃ o n, PlantRows q C.form k C.dummy C.mate X o n ∧
    Pulse.call (TJ.Extended.machine d k) (TJ.Extended.serves d k).det
      (q,C.form,X.site,C.dummy,C.mate) (Brook.empty X.pivot K) =
      Pulse.invoke ⟨o,n⟩

def Dispatch (d : Axis V) (C : Crag.Context U V K) (q : V → V) (p : V)
    (r : List V) (k : ℕ) (X : Label V K) :=
  if (Dale.flag C.star p X.site).val then Large d C q p r k X else Small d C q k X

omit [Fintype U] [DecidableEq U] in
theorem large (d : Axis V)
    (v : Dune.Input C.hub q C.form X.site p C.star C.dummy C.mate C.arms r k) :
    Large d C q p r k X := by
  obtain ⟨N,t,n,y,a,_⟩ := Dune.run d k v
  have z := Nat.le_of_add_left_le a.size
  obtain ⟨P,i,_⟩ := a
  obtain ⟨o,⟨u,f,_⟩,_⟩ := (Many.Extended.serves d k).solve (i.many v.pins) (z.trans v.size)
  have b := Dune.Begin.run y f
  obtain ⟨L,xs,b',rfl,rfl,_,_⟩ := begin_iff.mp b
  exact ⟨_,_,_,_,b',call_eq (p:=Dune.Begin d k (Many.Extended.machine d k))
    (x:=(C.arms,r,C.hub,q,C.form,X.site,p,C.star,C.dummy,C.mate))
    (Dune.det (w:=Many.Extended.machine d k) d k (Many.Extended.serves d k).det)
    ([],∅,Dune.empty V K) b⟩

omit [Fintype U] [DecidableEq U] in
theorem small (w : Ready d X.rows)
    (x : TJ.Input q C.form X.site C.dummy C.mate) (a : X.site.zone.card ≤ 2^k) :
    Small d C q k X := by
  obtain ⟨o,⟨m,b,_⟩,_⟩ := (TJ.Extended.serves d k).solve x a
  exact ⟨_,_,(single_iff w).mp b,call_eq (p:=TJ.Extended.machine d k)
    (x:=(q,C.form,X.site,C.dummy,C.mate)) (TJ.Extended.serves d k).det
    (Brook.empty X.pivot K) b⟩

theorem dispatch (w : Ready d X.rows) (x : Dale.Input C f q p r Q k)
    (z : Gale.Trek C.hub C.form s f (X.site::P) b)
    (y : Ford.Step C.hub C.form s f X.site u) : Dispatch d C q p r k X := by
  have zero := x.admission (y₀:=y) (z:=z)
  unfold Dispatch
  split
  · next h =>
    exact large d ⟨x.fullStar h,y.left,y.here,((Dale.flag_ok _ _ _).1.mp h).2,
      x.sparse.sub (subset_univ _),zero.zero,x.size⟩
  next h =>
    have a := (x.bridge (y₀:=y) (z:=z)).no (Bool.eq_false_iff.mpr h)
    have j : X.site.zone ⊆ C.starᶜ := fun _ m => mem_compl.mpr (disjoint_left.mp a m)
    have v := x.mirror.sub j
    exact small w ⟨v.clean y.left,(v.bright Subset.rfl).mp y.here,
      (x.sparse.sub (subset_univ _)).side v,zero.zero,zero.single⟩
      ((card_le_card j).trans (x.side.trans_le x.size))

end

end FastLDMI.Audit.Sites
