import GMP.Console.Offset

/-!
# Current-tree evaluation of corrected contacts across shells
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

namespace Bag

theorem SparseVersion.entry_away (u : B.SparseVersion c o X) (v : B.SparseVersion c' p Y)
    (lib : Valid h L) (l : B.Unused c) (r : B.Unused c')
    (tie : h.age c + h.age c' = 2*k+1)
    (far : Separated (h.terminalShell c) (h.terminalShell c'))
    (raw : h.plate c c' = h.rawProduct c c') :
    B.table c c' = (Refresh.mix B.U (h.stencil c) 0 + X) ⬝ᵥ
      B.current *ᵥ (Refresh.mix B.U (h.stencil c') 0 + Y) := by
  have sep : Separated o p := by
    intro J a b
    have i := u.shell.resolve_left (by rw [a]; simp)
    have j := v.shell.resolve_left (by rw [b]; simp)
    exact far J (i.symm.trans a) (j.symm.trans b)
  have rev : Separated (h.terminalShell c') (h.terminalShell c) :=
    fun J i j => far J j i
  rw [B.combined_value lib.lineage l r tie u.ver v.ver sep,entryWith,raw,rawProduct,
    u.disjoint lib r far,dotProduct_comm (h.stencil c) Y,v.disjoint lib l rev,
    zero_add,zero_add,CharTwo.add_self_eq_zero,add_zero,u.mix_value,v.mix_value]

variable (B : h.Bag) {ze zf : Thick.Four}

theorem thick_away (lib : Valid h L) (showing : Tour.Realizes G B.activeAt rot rank)
    (l : B.sense true e.row) (r : B.sense true f.row)
    (grade : h.rank e.row = h.rank f.row+1) (far : h.Apart e.row f.row)
    (x : Thick.Result B (h.upperPort e) ze) (y : Thick.Result B (h.lowerPort f) zf)
    (ux : Cords.Uniform ze.1 (decide (h.rank e.row%2 = 0)) ∧
      Cords.Uniform ze.2 (decide (h.rank e.row%2 = 0)))
    (uy : Cords.Uniform zf.1 (decide (h.rank f.row%2 = 0)) ∧
      Cords.Uniform zf.2 (decide (h.rank f.row%2 = 0))) :
    (B.view true).physical.A e f =
      Cords.both rank (Cords.leaves (n,zf.1)) (Cords.leaves (n,ze.1),Cords.leaves (n,ze.2)) +
      Cords.both rank (Cords.leaves (n,zf.2)) (Cords.leaves (n,ze.1),Cords.leaves (n,ze.2)) := by
  have pos : 0 < h.rank e.row := by omega
  have tie : h.age (h.upperPort e) + h.age (h.lowerPort f) = 2*k+1 := by
    change h.age (h.upper e.row e.actual) + h.age (h.lowerFace f.row f.actual) = _
    rw [h.lower_age]
    have := h.upper_age pos e.actual
    omega
  have left : B.Admitted true (h.upperPort e) :=
    B.admit_socket (e:=e) rfl l false (fun _ => pos)
  have right : B.Admitted true (h.lowerPort f) :=
    B.admit_socket (e:=f) rfl r true (by simp)
  have flip : (!decide (h.rank e.row%2 = 0)) = decide (h.rank f.row%2 = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    omega
  rw [← flip] at uy
  obtain ⟨o,X,u,a⟩ := x.fresh
  obtain ⟨p,Y,v,b⟩ := y.fresh
  have pair := u.entry_away v lib left.unused right.unused tie
    (separate_ports (B.known l) (B.known r) pos far)
    (first_apart (B.known l) (B.known r) grade far)
  rw [(B.view true).adjacent (i:=h.rank f.row) (e:=e) (f:=f)
    ⟨l,grade⟩ ⟨r,rfl⟩]
  change B.table _ _ = _
  rw [pair,Cords.split_columns,Cords.split_columns,
    B.touch_product showing x.old y.old ux.1 uy.1,
    B.touch_product showing a y.old ux.2 uy.1,
    B.touch_product showing x.old b ux.1 uy.2,
    B.touch_product showing a b ux.2 uy.2,
    mulVec_add,dotProduct_add,add_dotProduct,add_dotProduct]

theorem thick_contact (lib : Valid h L) (showing : Tour.Realizes G B.activeAt rot rank)
    (l : B.sense true e.row) (r : B.sense true f.row)
    (grade : h.rank e.row = h.rank f.row+1)
    (_plain : h.suspended f.row = false) (far : h.Apart e.row f.row)
    (x : Thick.Result B (h.upperPort e) ze) (y : Thick.Result B (h.lowerPort f) zf)
    (ux : Cords.Uniform ze.1 (decide (h.rank e.row%2 = 0)) ∧
      Cords.Uniform ze.2 (decide (h.rank e.row%2 = 0)))
    (uy : Cords.Uniform zf.1 (decide (h.rank f.row%2 = 0)) ∧
      Cords.Uniform zf.2 (decide (h.rank f.row%2 = 0))) :
    (B.view true).physical.A e f =
      Cords.both rank (Cords.leaves (n,zf.1)) (Cords.leaves (n,ze.1),Cords.leaves (n,ze.2)) +
      Cords.both rank (Cords.leaves (n,zf.2)) (Cords.leaves (n,ze.1),Cords.leaves (n,ze.2)) :=
  B.thick_away lib showing l r grade far x y ux uy

end Bag
end GMP.Panels.FrozenChart
