import FastLDMI.Tier.Groups

/-! # A new branch and the unchanged components of a motion -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier
open Polar Bundle Arbor Motion
noncomputable section

variable {V U K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {P : Book V K} {Y : Bin V K} {C D : V → Prop} {h i j : V}
  {M A N : Polar.Change V K} {e : U → V} {k : U} {q : V → ℤ}
  {x y : Store V K} {u θ : ℤ} {d : Decision V K} {f : V → K}

omit [DecidableEq V] [Field K] in
theorem Agrees.of_sub (p : ∀ i, C i → q i = q i)
    (m : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
      Span C e → block e A = block e M) : Agrees C q q M A := by
  classical
  let e := (Subtype.val : Subtype C → V)
  refine ⟨p,fun i j b w => ?_⟩
  obtain ⟨a,rfl⟩ := (both_span (Span.subtype C)).fill i b
  obtain ⟨b,rfl⟩ := (both_span (Span.subtype C)).fill j w
  exact congrFun (congrFun (m (Span.subtype C)) a) b


namespace Move
variable (z : Move P Y x M d u θ)
include z

theorem cut (s : Span (Group d h) e) :
    block e (stageMap x d M) =
      basis (d.forward.submatrix e e) * slide ((d.inside x.B).submatrix e e) * block e M := by
  rw [stageMap,block_right (z.local_lower.outside h) s,
    block_right ((Local.slide (inside d x)).outside h) s,block_slide s,
    block_basis (z.consistent.localForward.border h) s z.consistent.unit]

theorem fusion (p : d.mode h = .full) (w : d.group h = h) :
    FuseOn (Group d h) h d.row x.B (stageMap x d M) M := by
  intro U _ _ e s k b
  have eq : (d.inside x.B).submatrix e e = x.B.submatrix e e := by
    ext i j
    have a : d.group (e i) = h := s.mem i
    have m : d.mode (e i) = .full := (z.same (a.trans w.symm)).trans p
    simp [Decision.inside,a,show d.group (e j) = h from s.mem _,m]
  rw [z.cut s,eq,z.consistent.fan_piece s b (z.seed p w).normalized]
  rfl

theorem updated (p : d.mode h = .full) (w : d.group h = h) (n : ¬Many x d h) :
    Retag (Group d h) h d.row (stageMap x d M) M := by
  intro U _ _ e s k b
  have eq : x.B.submatrix e e = 0 := by
    ext i j
    by_contra v
    have r (i) : x.m (e i) = x.m h := by by_contra g; exact n ⟨_,s.mem i,g⟩
    exact z.old.border _ _ trivial trivial (show x.B (e i) (e j) ≠ 0 from v)
      ((r i).trans (r j).symm)
  rw [z.fusion p w s k b,eq,fuse,slide_zero,Matrix.mul_one]

theorem passive (m : x.m h = h) (p : d.mode h ≠ .full) :
    Agrees (fun i => x.m i = h) x.q x.q M (stageMap x d M) := by
  apply Agrees.of_sub (fun _ _ => rfl)
  intro U _ _ e s
  have t : Span (Group d (d.group h)) e := s.change fun i => by
    change x.m i = h ↔ d.group i = d.group h
    rw [eq_comm (a := d.group i),z.single_iff p,m,eq_comm]
  have off (i : U) : d.mode (e i) ≠ .full := by
    rw [z.same (show d.group (e i) = d.group h from t.mem i)]; exact p
  have b : d.forward.submatrix e e = 1 := by
    ext i j
    simp [Decision.forward,Decision.mix,Decision.rate,z.blank (off j),one_apply,s.inj.eq_iff]
  have c : (d.inside x.B).submatrix e e = 0 := by
    ext i j
    simp [Decision.inside,off i]
  rw [z.cut t,b,c,slide_zero,basis_one,Matrix.one_mul,Matrix.one_mul]

theorem grow (p : d.mode h = .full) (w : d.group h = h) (s : Many x d h) :
    Front P Y (Group d h) h (d.next x.m x.q u) (stageMap x d M)
      (.fork u d.row x.toBed x.nodes) (θ-u) := by
  have y := z.old.trim (z.where_group h)
  refine ⟨.fork (form (z.seed p w) y.toSheet (z.fusion p w) z.time.positive
    (z.shift_full p w) s (z.nontrivial s w)) y.stored,?_⟩
  apply Guard.of_below (z.clear.trim (z.where_group h)) (y.separated s)
  have t := z.time.positive
  omega

theorem node (m : x.m h = h) :
    Front P Y (fun i => x.m i = h) h x.q M (x.nodes h) θ := by
  have v := z.old.stored h trivial
  have g := z.clear h trivial
  rw [m] at v g
  have t : region All x.m h = (fun i => x.m i = h) := by ext; simp [region,All]
  rw [t] at v g
  exact ⟨v,g⟩

theorem still (m : x.m h = h) (p : d.mode h = .off) :
    Front P Y (fun i => x.m i = h) h (d.next x.m x.q u) (stageMap x d M) (x.nodes h) (θ-u) := by
  have f (i) (a : x.m i = h) : d.mode i = .off := by rw [← z.same (z.stable i),a,p]
  refine ⟨(z.node m).1.congr rfl ⟨fun i a => ?_,(z.passive m (by rw [p]; decide)).2⟩,
    (z.node m).2.mono (sub_le_self _ z.time.positive.le)⟩
  simp [Decision.next,Decision.step,f i a]

end Move

end
end FastLDMI.Tier
