import GMP.Panels.Thick.Thin

/-!
# Support of a corrected terminal

The part of a replacement confined to used positions lies in the
terminal's own shell.  It is therefore orthogonal to the raw stencil
of any available terminal with a different shell.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input
open GMP.Trail GMP.Contact GMP.Cords GMP.Refresh Matrix Finset
open scoped Classical Matrix

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B : h.Bag} {c c' : h.Terminal}
  {e f : h.Badge} {L : Trail.Library} {x : Node n m} {J : h.Peak}
  {o p : Option h.Peak} {X Y : SignalSpace n m}
  {rot rank : ℕ → ℕ}

attribute [local irreducible] pack

theorem Named.shell_id {v : Mark} (named : h.Named c v)
    (key : h.terminalShell c = some J) : v.1 = h.topID J := by
  cases named with
  | src => cases key
  | input g j live =>
    cases g with
    | inl K =>
      obtain rfl : K = J := Option.some.inj key
      rfl
    | inr => cases key
  | output d b =>
    obtain ⟨K|q,j,u,r,s⟩ := d
    · obtain rfl : K = J := Option.some.inj key
      rfl
    cases key

theorem separate_ports (l : h.allocatedRow e.row) (r : h.allocatedRow f.row)
    (pos : 0 < h.rank e.row) (far : h.Apart e.row f.row) :
    Bag.Separated (h.terminalShell (h.upperPort e)) (h.terminalShell (h.lowerPort f)) := by
  have left : h.Named (h.upperPort e) (h.upTag e.row) :=
    h.socket_named (e:=e) rfl l false (fun _ => pos)
  have right : h.Named (h.lowerPort f) (h.loTag f.row) :=
    h.socket_named (e:=f) rfl r true (by simp)
  intro J atL atR
  have u : h.crest e.row = h.topID J := left.shell_id atL
  have v : h.crest f.row = h.topID J := right.shell_id atR
  exact (far.resolve_left (u.trans_ne (h.id_pos J).ne')) (v.trans u.symm)

namespace Bag

theorem SparseVersion.site (rep : B.SparseVersion c o X) (nz : X x ≠ 0) :
    ∃ J : h.Peak, h.terminalShell c = some J ∧ x ∈ B.localPositions J := by
  by_cases raw : B.offset c x = 0
  · obtain ⟨v,loc,_⟩ := rep
    cases v with
    | full => contradiction
    | @localize J X d =>
      obtain ⟨mem,used⟩ := d.local_mem (x:=x) (by rwa [Pi.add_apply,raw,add_zero])
      refine ⟨J,(loc.resolve_left (by simp)).symm,(B.local_iff used J).mpr ?_⟩
      exact ((h.mem_top (h.peak J)).mp mem).1
  exact B.offset_used raw

theorem SparseVersion.disjoint (rep : B.SparseVersion c o X)
    (lib : Valid h L) (l : B.Unused c')
    (far : Separated (h.terminalShell c) (h.terminalShell c')) :
    X ⬝ᵥ h.stencil c' = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_contra nz
  have used := rep.ver.primary (left_ne_zero_of_mul nz)
  obtain ⟨J,u,inJ⟩ := rep.site (left_ne_zero_of_mul nz)
  obtain ⟨K,v,inK⟩ := B.touched lib l (right_ne_zero_of_mul nz) used
  have eq : J = K := Subtype.ext (h.same_top (h.peak J) (h.peak K)
    (((B.local_iff used J).mp inJ).symm.trans ((B.local_iff used K).mp inK)))
  exact far J u (v.trans (congrArg some eq.symm))

theorem SparseVersion.mix_value (rep : B.SparseVersion c o X) :
    Refresh.mix B.U (h.stencil c) X = Refresh.mix B.U (h.stencil c) 0 + X := by
  funext i
  by_cases used : i ∈ B.U
  · simp [Refresh.mix,used]
  have nil : X i = 0 := not_not.mp (mt rep.ver.primary used)
  simp [Refresh.mix,used,nil]

end Bag
end GMP.Panels.FrozenChart
