import LDMI.Border

/-! Insertion into a partition layer. P lists the strict ancestors of
the new label, U is the nonempty union of selected blocks. -/
open Finset
namespace LDMI

variable {V K W : Type*} [DecidableEq V] {f : Frame V} {d : Dual V W}
  {P U : Finset V} {b k h i j x g : V}

structure Seat (f : Frame V) (d : Dual V W) (P U : Finset V) : Prop where
  sub : U ⊆ f.core d.cuts
  paired : Paired f.mate U
  hit : (f.real ∩ U).Nonempty
  sky : P ⊆ d.cuts
  under : ∀ k ∈ P, U ⊆ d.inside k
  tip : ∀ k ∈ P, f.mate k ∉ U
  part : ∀ k ∈ d.cuts, k ∉ P → d.bag k ⊆ U ∨ Disjoint (d.bag k) U

namespace Seat
variable (w : Seat f d P U)
include w

theorem bud (hk : k ∈ P) : k ∉ U := fun e => w.tip k hk (w.paired.mem e)

theorem up (l : Lam f d) (hh : h ∈ d.cuts) (hk : k ∈ P) (he : k ∈ d.inside h) :
    h ∈ P := by
  by_contra hn
  rcases w.part h hh hn with hs|hs
  · exact w.bud hk (hs (d.under h he))
  · obtain ⟨i,hi⟩ := w.hit
    have hi' := (mem_inter.mp hi).2
    exact disjoint_left.mp hs (d.under h (l.trans hh (w.sky hk) he (w.under k hk hi'))) hi'

theorem align (hk : k ∈ d.cuts) (nk : k ∉ P) (hi : i ∈ d.bag k) (hj : j ∈ d.bag k) :
    i ∈ U ↔ j ∈ U := by
  rcases w.part k hk nk with e|e
  · exact iff_of_true (e hi) (e hj)
  · exact iff_of_false (disjoint_left.mp e hi) (disjoint_left.mp e hj)
end Seat

variable [Field W] [Field K]
set_option linter.unusedSectionVars false

def Dual.offset (d : Dual V W) (P : Finset V) (i : V) : W :=
  ∑ k ∈ d.cuts, if (i ∈ d.inside k ↔ k ∈ P) then 0 else d.q k

def Dual.enclose (d : Dual V W) (f : Frame V) (P U : Finset V) (b x : V) : Dual V W where
  cuts := insert b d.cuts
  inside := fun k => if k = b then insert (f.mate b) U
    else if k ∈ P then insert b (insert (f.mate b) (d.inside k)) else d.inside k
  q := fun k => if k = b then 0 else d.q k
  a := fun i => if i = b then d.offset P x - d.a x else
    if i = f.mate b then -(d.offset P x - d.a x) else d.a i

def State.extend (r : State V K W) (f : Frame V) (U : Finset V) (b x g : V) : Mat V K :=
  border r.A b (f.mate b) (fun i => if i ∈ U then r.A x i else 0)
    (fun i => if i ∈ U then 0 else r.A g i) (r.A x g)

def State.wrap (r : State V K W) (f : Frame V) (P U : Finset V) (b x g : V) : State V K W :=
  {r with d := r.d.enclose f P U b x, A := pivot (r.extend f U b x g) b (f.mate b)}

variable [Fintype V] [LinearOrder W] [IsStrictOrderedRing W]
  {I : Problem V K W} {r : State V K W}

structure Wrap (I : Problem V K W) (r : State V K W) (P U : Finset V) (b x g : V) : Prop where
  old : Ordinary I r
  seat : Seat I.f r.d P U
  bank : b ∈ I.f.bank
  fresh : b ∉ r.d.cuts
  live : x ∈ r.live I.f
  out : x ∉ U
  enter : g ∈ U
  tight : r.d.Tight r.A x g

namespace Wrap
variable (w : Wrap I r P U b x g)
include w
local notation "s" => r.wrap I.f P U b x g
local notation "t" => I.f.mate b

theorem free : b ∉ r.live I.f ∧ t ∉ r.live I.f :=
  w.old.lam.ok.unused w.old.lam.bank w.old.req w.bank w.fresh
theorem ne : b ≠ t := (w.old.lam.ok.ne w.bank).symm
theorem lk (hk : k ∈ r.d.cuts) : k ≠ b := fun e => w.fresh (e ▸ hk)
theorem lb (hi : i ∈ r.live I.f) : i ≠ b := fun e => w.free.1 (e ▸ hi)
theorem lt (hi : i ∈ r.live I.f) : i ≠ t := fun e => w.free.2 (e ▸ hi)
theorem part_live : U ⊆ r.live I.f := w.seat.sub.trans w.old.core_live
theorem g_live : g ∈ r.live I.f := w.part_live w.enter
theorem new_live : (s).live I.f = insert b (insert t (r.live I.f)) := by
  change I.f.live (insert b r.d.cuts) r.S = _
  unfold State.live Frame.live Frame.core
  rw [Frame.aux_insert]; grind

theorem cuts : (s).d.cuts = insert b r.d.cuts := rfl
theorem cut : b ∈ (s).d.cuts := mem_insert_self ..
theorem more : r.d.cuts ⊆ (s).d.cuts := subset_insert ..
theorem zero : (s).d.q b = 0 := if_pos rfl
theorem q (hk : k ∈ r.d.cuts) : (s).d.q k = r.d.q k := if_neg (w.lk hk)
theorem a (hi : i ∈ r.live I.f) : (s).d.a i = r.d.a i := by
  simp [State.wrap,Dual.enclose,w.lb hi,w.lt hi]
theorem ab : (s).d.a b = r.d.offset P x - r.d.a x := if_pos rfl
theorem atip : (s).d.a t = -(r.d.offset P x - r.d.a x) := by
  simp [State.wrap,Dual.enclose,w.ne.symm]

theorem inside : (s).d.inside b = insert t U := if_pos rfl

theorem old_inside (hk : k ∈ r.d.cuts) :
    (s).d.inside k = if k ∈ P then insert b (insert t (r.d.inside k)) else r.d.inside k :=
  if_neg (w.lk hk)

theorem under (hk : k ∈ P) :
    (s).d.inside k = insert b (insert t (r.d.inside k)) := by
  rw [w.old_inside (w.seat.sky hk),if_pos hk]

theorem rest (hk : k ∈ r.d.cuts) (nk : k ∉ P) :
    (s).d.inside k = r.d.inside k := by rw [w.old_inside hk,if_neg nk]

theorem old_bag (hk : k ∈ r.d.cuts) :
    (s).d.bag k = if k ∈ P then insert b (insert t (r.d.bag k)) else r.d.bag k := by
  unfold Dual.bag
  rw [w.old_inside hk]; split <;> grind

theorem iff_old (hk : k ∈ r.d.cuts) (hi : i ∈ r.live I.f) :
    i ∈ (s).d.inside k ↔ i ∈ r.d.inside k := by
  rw [w.old_inside hk]; split <;> simp [w.lb hi,w.lt hi]

theorem bud_iff (hk : k ∈ r.d.cuts) : b ∈ (s).d.inside k ↔ k ∈ P := by
  rw [w.old_inside hk]; have n : b ∉ r.d.inside k := fun e => w.free.1 (w.old.body hk e)
  split <;> grind

theorem tip_iff (hk : k ∈ r.d.cuts) : t ∈ (s).d.inside k ↔ k ∈ P := by
  rw [w.old_inside hk]; have n : t ∉ r.d.inside k := fun e => w.free.2 (w.old.body hk e)
  split <;> grind

theorem iff_in (hi : i ∈ r.live I.f) : i ∈ (s).d.inside b ↔ i ∈ U := by
  rw [w.inside]; simp [w.lt hi]

theorem below : (s).d.below b = r.d.cuts ∩ U := by
  have n : b ∉ U := fun e => w.free.1 (w.part_live e)
  have m : t ∉ r.d.cuts := fun e => w.free.2 (w.old.bud_live e)
  unfold Dual.below; rw [w.inside,w.cuts]; have := w.ne; grind

theorem unchanged (hk : k ∈ r.d.cuts) (nk : k ∉ P) : (s).d.below k = r.d.below k := by
  have n : b ∉ r.d.inside k := fun e => w.free.1 (w.old.body hk e)
  unfold Dual.below; rw [w.rest hk nk,w.cuts]; grind

theorem reals (hk : k ∈ r.d.cuts) : (s).d.reals I.f k = r.d.reals I.f k := by
  ext i
  simp only [Dual.mem_reals]
  exact and_congr_right fun hi => w.iff_old hk (w.old.real_live hi)

theorem old_sub (hk : k ∈ r.d.cuts) (hh : h ∈ r.d.cuts) (e : r.d.bag k ⊆ r.d.inside h) :
    (s).d.bag k ⊆ (s).d.inside h := by
  rw [w.old_bag hk,w.old_inside hh]
  have := fun m : k ∈ P => w.seat.up w.old.lam hh m (e (r.d.center k))
  split <;> split <;> grind

theorem old_disj (hk : k ∈ r.d.cuts) (hh : h ∈ r.d.cuts)
    (e : Disjoint (r.d.bag k) (r.d.bag h)) : Disjoint ((s).d.bag k) ((s).d.bag h) := by
  have n : ¬ (k ∈ P ∧ h ∈ P) := fun a => disjoint_left.mp e
    (r.d.under k (w.seat.under k a.1 w.enter)) (r.d.under h (w.seat.under h a.2 w.enter))
  have u := w.old.bag_live hk
  have v := w.old.bag_live hh
  have z := w.free
  rw [w.old_bag hk,w.old_bag hh]
  split <;> split <;> grind

theorem new_nest (hk : k ∈ r.d.cuts) :
    (s).d.bag k ⊆ (s).d.inside b ∨ (s).d.bag b ⊆ (s).d.inside k ∨
      Disjoint ((s).d.bag k) ((s).d.bag b) := by
  have e : (s).d.bag b = insert b (insert t U) := by rw [Dual.bag,w.inside]
  rw [w.old_bag hk,w.inside,e]
  split
  · rename_i hp
    right; left
    rw [w.under hp]
    have := w.seat.under k hp
    grind
  · rename_i hp
    rcases w.seat.part k hk hp with hs|hs
    · exact Or.inl (hs.trans (subset_insert ..))
    have := w.old.bag_live hk
    have z := w.free
    exact Or.inr (Or.inr (by grind))

theorem lam : Lam I.f (s).d := by
  have pair := paired_two (m := I.f.mate) w.ne rfl (w.old.lam.ok.inv b)
  have core : I.f.core (s).d.cuts = insert b (insert t (I.f.core r.d.cuts)) := by
    rw [w.cuts,Frame.core,Frame.aux_insert,Frame.core]; grind
  refine ⟨w.old.lam.ok,insert_subset w.bank w.old.lam.bank,?_,?_,?_,?_,?_⟩
  · intro h hh
    rw [w.cuts,mem_insert] at hh
    rcases hh with eq|hh
    · subst h
      rw [w.inside]; have := w.ne
      have n : b ∉ U := fun e => w.free.1 (w.part_live e)
      grind
    exact (w.iff_old hh (w.old.bud_live hh)).not.mpr (w.old.lam.out h hh)
  · intro h hh
    rw [w.cuts,mem_insert] at hh
    rcases hh with eq|hh
    · subst h
      rw [Dual.bag,w.inside,show insert b (insert t U) = ({b,t} : Finset V) ∪ U by grind]
      exact pair.union w.seat.paired
    rw [w.old_bag hh]
    split
    · rw [show insert b (insert t (r.d.bag h)) = ({b,t} : Finset V) ∪ r.d.bag h by grind]
      exact pair.union (w.old.lam.paired h hh)
    exact w.old.lam.paired h hh
  · intro h hh
    rw [core]
    rw [w.cuts,mem_insert] at hh
    rcases hh with eq|hh
    · subst h
      rw [Dual.bag,w.inside]; have := w.seat.sub; grind
    rw [w.old_bag hh]
    have := w.old.lam.sub _ hh
    split <;> grind
  · intro h hh
    rw [w.cuts,mem_insert] at hh
    rcases hh with eq|hh
    · subst h
      obtain ⟨i,hi⟩ := w.seat.hit
      obtain ⟨m,n⟩ := mem_inter.mp hi
      exact ⟨i,Dual.mem_reals.mpr ⟨m,(w.iff_in (w.part_live n)).mpr n⟩⟩
    rw [w.reals hh]; exact w.old.lam.hit h hh
  · intro h hh k hk ne
    rw [w.cuts,mem_insert] at hh
    rcases hh with eq|hh
    · subst h
      have e := w.new_nest ((mem_insert.mp hk).resolve_left (Ne.symm ne))
      rw [disjoint_comm]; tauto
    rw [w.cuts,mem_insert] at hk
    rcases hk with eq|hk
    · subst k
      exact w.new_nest hh
    rcases w.old.lam.nest h hh k hk ne with e|e|e
    · exact Or.inl (w.old_sub hh hk e)
    · exact Or.inr (Or.inl (w.old_sub hk hh e))
    exact Or.inr (Or.inr (w.old_disj hh hk e))

theorem sum_dist (i j : V) : (s).d.distance i j =
    ∑ k ∈ r.d.cuts, if (i ∈ (s).d.inside k ↔ j ∈ (s).d.inside k) then 0 else r.d.q k := by
  rw [Dual.distance,w.cuts,sum_insert w.fresh,w.zero,ite_self,zero_add]
  exact sum_congr rfl fun k hk => by rw [w.q hk]

theorem dist_old (hi : i ∈ r.live I.f) (hj : j ∈ r.live I.f) :
    (s).d.distance i j = r.d.distance i j := by
  rw [w.sum_dist]
  exact sum_congr rfl fun k hk => by simp [w.iff_old hk hi,w.iff_old hk hj]

theorem dist_b (hi : i ∈ r.live I.f) : (s).d.distance i b = r.d.offset P i := by
  rw [w.sum_dist]
  exact sum_congr rfl fun k hk => by simp [w.iff_old hk hi,w.bud_iff hk]

theorem dist_t (hi : i ∈ r.live I.f) : (s).d.distance i t = r.d.offset P i := by
  rw [w.sum_dist]
  exact sum_congr rfl fun k hk => by simp [w.iff_old hk hi,w.tip_iff hk]

theorem dist (hi : i ∈ r.live I.f) (ni : i ∉ U) (hj : j ∈ U) :
    r.d.distance i j = r.d.offset P i + r.d.offset P j := by
  have lj := w.part_live hj
  have eq := w.lam.bud_path w.cut ((w.iff_in hi).not.mpr ni) ((w.iff_in lj).mpr hj)
  rw [w.dist_old hi lj,w.dist_b hi,(s).d.symm b j,w.dist_b lj] at eq
  exact eq

end Wrap
end LDMI
