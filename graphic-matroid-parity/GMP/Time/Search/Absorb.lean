import GMP.Time.Search.Guidebook

/-!
# Paid updates of the predecessor tables

Only the seed has a possibly different predecessor in the new
directory. All old members of the newly formed block read it via
the name of their current class.
-/

namespace GMP.Search.Change.Directory

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

def absorb (z : (Plan × Roll.Data) × Directory) : Run (Roll.Data × Directory) :=
  Cost.bind (seed z.1.1) fun b =>
  Cost.bind (Cost.frame Union.combine ((z.1.1.anchor,z.2.1.parent),z.1.2,b,
    z.2.1.rep,z.2.1.label,z.2.2)) fun v =>
  Cost.bind (Cost.frame redirect ((v.2.1,v.2.2.2),(v.2.2.1,v.1.1),v.1.2)) fun u =>
  ret (u.1.1,(u.1.2.1,u.1.2.2.1,u.2),u.1.2.2.2)

theorem absorb_checked : Checked Bit absorb := by
  certify_cost [seed_checked,Union.combine_checked,redirect_checked]

variable {n m k : ℕ} {x y z b : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {c : Config (Node n m)} {q : Directory} {r : Roll.Data}

theorem absorb_val (d : Plan) (r : Roll.Data) (q : Directory) :
    let u := Union.combine (r,(seed d).1,q.regroup)
    absorb ((d,r),q) =
      ((u.1.1,pack u.1.2.2 (redirect ((u.1.2.1,d.anchor),q.1.parent)).1),
        (seed d).2 + (u.2 + ((redirect ((u.1.2.1,d.anchor),q.1.parent)).2 + 0 + 1) + 1) + 1) :=
  rfl

theorem kept (ok : valid A s t) (a : q.Represents t)
    (l : Lump t w d xs b) {v : Union.Data}
    (shape : Union.Valid v (Tree.capacity n m))
    (names : ∀ z, v.root (num z) = num (Union.merged t b xs z)) :
    let p := (redirect ((num b,d.anchor),q.1.parent)).1
    (pack v p).Represents w := by
  intro p
  have eq (z : Node n m) : (pack v p).1.block (num z) = num (w.block z) := by
    rw [l.block]
    exact names z
  refine ⟨shape,(redirect_size ..).trans a.size,eq,?_⟩
  intro z
  rw [Guide.upNum,eq]
  change Union.elt p (num (w.block z)) = _
  have hz : num (w.block z) < q.1.parent.size := a.size.symm ▸ bound _
  rw [redirect_get _ _ _ _ hz,l.pred]
  have carry := a.models.parent_eq (w.block z)
  rw [Guide.upNum,up,a.models.name_eq,l.prior ok.1.2.2.1] at carry
  simp only [Names.injective.eq_iff]
  split
  · rfl
  exact carry

theorem absorb_spec (ok : valid A s t) (a : q.Represents t)
    (act : Action A s t k x y w d xs live)
    (roll : r = Roll.encode ((config A s).height w) live xs) :
    let out := absorb ((d,r),q)
    out.1.1 = r ∧ out.1.2.Represents w ∧
      out.2 + out.1.2.allowance ≤ 13 + 54*xs.length + q.allowance := by
  subst r
  obtain ⟨b,l⟩ := act.lump ok
  have roster := act.roster ok
  have fixed := l.names ok.2.2.1.tracked.names roster
  obtain ⟨same,seedEq,shape,names,cost⟩ :=
    Union.combine_spec (lev := (config A s).height w) (live := live) a.shape a.denotes
      fixed (l.names_once roster)
  have cert := kept ok a l shape names
  simp only [absorb_val,l.target,seedEq]
  refine ⟨same,cert,?_⟩
  rw [allowance,cert.size,unpack,allowance,a.size]
  have sc := seed_cost d
  have rc := redirect_cost (num b) d.anchor q.1.parent
  omega

end GMP.Search.Change.Directory
