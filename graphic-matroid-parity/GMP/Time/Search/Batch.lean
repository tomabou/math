import GMP.Time.Search.Append
import GMP.Tree.Sorted
import GMP.Panels.Word.PublishAll

/-!
# Applying a batch to the mutable label directory

Parent references are read before redirects. The same arrival list
is retained for registration of cuts and external search devices.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

abbrev Order := Plan × Roll.Data
abbrev Group := Directory × Timeline.Table × Routes.Paths

namespace Group

abbrev directory (a : Group) := a.1
abbrev timeline (a : Group) := a.2.1
abbrev paths (a : Group) := a.2.2

def charge (a : Group) := a.directory.allowance + Timeline.amount a.timeline

def publish (z : Order × Group) : Run (Order × Group) :=
  let q := z.2.directory
  let reserve := (z.1.1,q.2)
  Cost.bind (Cost.frame Routes.Side.publish
    (reserve,(z.1.1.route,z.1.2),q.1,z.2.2)) fun a =>
  Cost.bind (Cost.frame Directory.absorb
    ((a.1.1,a.2.2.2),(a.1.1,a.2.1),a.2.2.1,a.1.2)) fun b =>
  ret ((b.1.1,b.2.1),b.2.2,b.1.2)

theorem publish_checked : Checked Bit publish := by
  certify_cost [Routes.Side.publish_checked,Directory.absorb_checked]

variable {n m k : ℕ} {x y : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {a : Group} {r : Roll.Data}

structure Ready (a : Group) (t : State (Node n m) Bit) : Prop where
  guide : a.directory.Represents t
  slots : Timeline.Stores a.timeline t.vl
  image : ∃ V, Routes.Image a.paths t V
  named : Routes.Named a.paths t

theorem Ready.publish (h : Ready a t) (ok : valid A s t) (post : valid A s w)
    (act : Action A s t k x y w d xs live)
    (roll : r = Roll.encode ((config A s).height w) live xs) :
    let u := Group.publish ((d,r),a)
    u.1.1 = (d,r) ∧ Ready u.1.2 w ∧
      u.2 + u.1.2.charge ≤ 33 + 186*xs.length + a.charge := by
  obtain ⟨V,img⟩ := h.image
  obtain ⟨same,keep,pushed,img2,named,one⟩ :=
    Routes.Side.publish_spec act ok post.2.2.1 h.guide.models h.slots img h.named roll
  obtain ⟨rs,good,two⟩ := Directory.absorb_spec ok h.guide act roll
  rcases a with ⟨⟨⟨rep,label,parent⟩,bags⟩,slots,tape⟩
  simp only [directory,timeline,paths] at same keep rs one two
  simp only [Group.publish,Cost.bind,Cost.frame,ret,same,keep,rs]
  refine ⟨trivial,⟨good,pushed,img2,named⟩,?_⟩
  simp only [charge,directory,timeline]
  omega

end Group

abbrev Flags := Tags.Table × Cuts.Book

namespace Flags

def publish (z : Order × Flags) : Run (Order × Flags) :=
  Cost.bind (Cost.frame Tags.promote ((z.1.1,z.2.2),z.1,z.2.1)) fun a =>
  Cost.bind (Cost.frame Cuts.Book.append ((a.1.1,a.2.2),(a.1.1,a.2.1),a.1.2)) fun b =>
  ret ((b.1.1,b.2.1),b.1.2,b.2.2)

theorem publish_checked : Checked Bit publish := by
  certify_cost [Tags.promote_checked,Cuts.Book.append_checked]

variable {n m k : ℕ} {x y : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {a : Flags} {r : Roll.Data}

structure Ready (a : Flags) (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m)
    (t : State (Node n m) Bit) : Prop where
  tags : Tags.Stores a.1 (config A s) t
  cuts : ∃ f, a.2.Holds t f

theorem Ready.publish (h : Ready a A s t) (ok : valid A s t)
    (act : Action A s t k x y w d xs live)
    (roll : r = Roll.encode ((config A s).height w) live xs) :
    let u := Flags.publish ((d,r),a)
    u.1.1 = (d,r) ∧ Ready u.1.2 A s w ∧ u.2 ≤ 54 + 17*xs.length := by
  obtain ⟨f,q⟩ := h.cuts
  obtain ⟨same,tags,cost⟩ := Tags.promote_spec ok h.tags act roll
  obtain ⟨keep,cuts,bill⟩ := Cuts.Book.append_spec q ok act roll
  simp only [Flags.publish,Cost.bind,Cost.frame,same,keep,ret]
  exact ⟨trivial,⟨tags,cuts⟩,by omega⟩

end Flags
end GMP.Search.Change
