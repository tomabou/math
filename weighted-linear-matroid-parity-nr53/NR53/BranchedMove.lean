import NR53.BranchedState
import NR53.BranchedReset

/-! The semantics of a normalized flat signed dictionary. Costs are exact for every attainable final set of singletons, including nonoptimal completions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
section
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}

section
open Ordinary

def seed (z : Ordinary.Key F) : Depot F := (z,fun _ => blankPile F)

theorem capture {y : Ordinary.Key F}
    (a : Presents A J S w L y) (u : Completed A J S) : Ready A w J S L (seed y) := by
  obtain ⟨B,n,D,R,e,place,f,s,q,z⟩ := a
  have c := q.toPhysical
  obtain ⟨m,v⟩ := c.singles
  let g := fun i : ↥S => R.hub (R.tag (.inr i))
  have one (i : ↥S) : m (g i) = R.tip (.inr i) :=
    ((v _ (c.dummy_gate i)).only _ (R.own _).symm).symm
  have pin : Pins f m g y.2 := by
    refine ⟨c.dummy_gate,?_,?_,fun i => by rw [one,z]⟩
    · intro j h
      obtain ⟨k,b⟩ := R.exists_tip (R.ofAxis j)
      have t : R.hub (R.tag k) = j := (congrArg R.hub b).trans (c.gate_head h)
      rcases k with k|k
      · have a' := (c.name_off (.inl k)).mpr (by simp)
        exact (a' (by rw [t];exact h)).elim
      · exact ⟨k,t⟩
    · intro i j e
      simp only [one] at e
      exact Sum.inr.inj (c.old_tags (congrArg R.ofAxis e))
  have o := q.on_root y.2
  let x := start (seed y) 0
  let P := seedParts R x.1.1
  have root : Stacked R x P :=
    ⟨⟨o.data,o.pair,o.base,o.same⟩,c.clean,Loaded.leaves (fun _ => rfl)⟩
  have free (i : Fin n) (h : f i) : y.1.2 i.val = 0 :=
    q.zero i (by rw [q.isolated.onGate i h];exact one_ne_zero)
  refine Chart.ready (g:=g) (f:=f) (m:=m) (R:=R) (P:=P)
    ⟨root,⟨root.saved.shape paint_odd,paint_odd,q.isolated,fun _ => c.gate_head,
      v,fun _ _ => rfl⟩,fun _ _ h => c.old_tags (congrArg R.ofAxis h),pin,
      free,?_,fun _ _ => rfl,?_⟩
  · intro i
    change y.1.2 (m (g i)).val = _
    have e := congrFun q.price (.inr i)
    rw [one]
    simpa only [pairPrice,evalAt,free _ (c.dummy_gate i),add_zero,Ordinary.charge,Sum.elim_inr] using e
  · intro T t v
    have eq : axes m g T = taken R T := by simp only [axes,one,taken]
    have fee {K : Selection p} {Q : Finset (Name p S)} (d : Describes J K S S Q) :
        (∑ j ∈ Q, pairPrice R (evalAt n y.1.2) j) = 2*(cost w K - cost w J) := by
      rw [q.price,d.total_charge,slack]
      unfold potential
      ring
    rw [eq,show P = leaves R (evalAt n y.1.2) (Front.paint n x.1.1) from rfl,leaf_sets]
    constructor
    · rintro ⟨Q,b,i,e⟩
      obtain ⟨K,_,d⟩ := describe J Q
      have p := c.not_temp b d
      exact ⟨K,(s _ _).mp ((c.combined_test ((s _ _).mpr u) p t).mp i),e.symm.trans (fee p)⟩
    · rintro ⟨K,h,rfl⟩
      obtain ⟨Q,d⟩ := encode J K (Subset.refl S)
      exact ⟨Q,c.only_real d,(c.combined_test ((s _ _).mpr u) d t).mpr ((s _ _).mpr h),fee d⟩

end

/-! After resetting the isolated source, the output is again a complete stored dictionary. The abstract meaning of real parts is transported through both push and pop steps. -/
section

namespace Chart
variable (a : Chart A w J S (Ordinary.shift L M) z R P f m g)
include a

theorem moved_ready [Fintype H] (c : Feasible A w L J S) :
    Ready A w J S L (moved z M) := by
  have j := walk (a.stacked M)
  have p := a.portals c
  obtain ⟨V,K,v,k,N,B,Q,u,y,_,s,_,_⟩ := j.portals p a.bij
  obtain ⟨t,l,e⟩ := j.fixed_gates p
  have b : Meaning B Q f m g A w J := by
    intro T h w
    rw [← a.meaning T h w]
    symm
    apply s.scalar (axes m g T).toList
    intro i hi
    obtain ⟨q,h,g⟩ := a.pins.mates T i (mem_toList.mp hi)
    exact ⟨q,h,Or.inr g.symm⟩
  refine rearm (M:=M) u y a.pins ?_ b ?_ ?_
  · intro i z
    exact (congrArg Prod.fst (t _ z (a.flat _ z))).trans (a.flat _ z)
  · rw [run,e]
    change (0:ℤ) - (↑(2*M:ℕ):ℤ) = _
    omega
  · intro i
    rw [run,l _ (a.pins.marked i)]
    change z.1.1.2 (m (g i)).val - (↑(2*M:ℕ):ℤ) = _
    rw [a.value]
    simp only [Ordinary.shift];omega

end Chart

theorem Ready.moved (a : Ready A w J S (Ordinary.shift L M) z)
    (c : Feasible A w L J S) :
    Ready A w J S L (Branched.moved z M) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,q⟩ := a
  exact q.moved_ready c

end

end

/-! A single stack execution produces both the next persistent state and the terminal equality graph. Prices on isolated rows are replaced by a charged scan. -/
section
open Front
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {r M : I → ℕ} {x : I → Cabinet F} {d : I → Mem ℕ} {z : I → Depot F}
  {live : I → Mem Bool} {T : I → ℝ}

theorem fixed_start : Fixed F (fun y : Depot F × ℕ => start y.1 y.2) := by
  have u := Fixed.var (F:=F) (X:=Depot F × ℕ)
  have t := (Fixed.num 2).times u.snd
  have a := u.fst.fst.fst.pair ((Fixed.int 0).pair (t.pair t.empty))
  exact (a.pair ((Fixed.num 0).pair (Fixed.lit 0).empty.empty)).pair u.fst.snd

theorem paid_close (h : Budget T) (u : ∀ i, ((x i).1.1.1.1.1.1:ℝ) ≤ T i) :
    Paid F (fun i => (x i,d i)) (fun i => close (x i) (d i)) T := by
  let a := fun i => (x i,d i)
  let X := Cabinet F × Mem ℕ
  have v := Fixed.var (F:=F) (X:=X)
  have w := Fixed.var (F:=F) (X:=X × ℕ)
  have b := w.fst.fst.fst.fst.fst
  have y := (b.fst.snd.snd.snd.get w.snd).isZero
  have f := Fixed.by_test y (b.snd.get w.snd) (.int 0)
  have g := v.fst.fst.fst.fst.fst
  have q := g.fst.fst.payTab (.int 0) f a h u
  exact (((g.paid a h).pair q).pair (v.snd.paid a h)).pair (v.fst.snd.paid a h)

def release (z : Depot F) (M : ℕ) := (moved z M,terminal z M)

end

end NR53.Branched
