import NR53.PinQueueRunCost
import NR53.BalanceArchive
import NR53.RibbonReady
import NR53.BalanceAlign

/-! A recursive description of the stamps in the maximal-run packet, written in reverse postorder. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Traffic
open Roll Finset Rapid Wedge Wedge.Spin Wedge.Spin.Fold Branched.Reduce
open Front
open Bands
open scoped Classical
variable {F : Type} [Field F] {n e d k j : ℕ} {z : Layer F}
  {b c : Bands.Stamp n} {i : Fin n} {L G : Set (Fin n)} {lit : Mem Bool}
  {xs ys us : List (Bands.Stamp n)} {vs ws : List (Slip F (Fin n))} {t : Replace.Packet F}

section
open Splitter (live on_list band_live grid_live)

def group (n : ℕ) (z : Layer F) (j : ℕ) : Set (Fin n) :=
  {i | i.val ∈ live n z ∧ z.1.2.1 i.val = j}

theorem focus_eq (g : Rapid.Good n z) (i : Fin n) :
    i ∈ group n z (pivot z) ↔ band z i.val = true := by
  rw [band_live (d:=0) g,grid_live]
  change (_ ∧ _) ↔ _
  rw [on_list,and_assoc]

inductive Route (n : ℕ) : ℕ → Layer F → List (Bands.Stamp n) → Prop
  | nil {z : Layer F} {e : ℕ} (t : pending z = false) : Route n (e+1) z []
  | node {z : Layer F} {e : ℕ} {b : Bands.Stamp n} {xs ys : List (Bands.Stamp n)}
    (a : pending z = true) (m : b.1 = group n z (pivot z)) (j : b.2.val = pivot z)
    (u : Route n e (Splitter.descend z) xs) (v : Route n e (tail z) ys) :
    Route n (e+1) z (ys ++ b :: xs)

def slip (z : Layer F) (i : Fin n) : Slip F (Fin n) :=
  let x := merged z (Rapid.width z)
  ⟨group n z (pivot z),i,x.1.2.2.1,x.1.2.2.2.1,fun k => x.2 k.val⟩

theorem appended (g : Rapid.Good n z) (a : pending z = true)
    (r : Stack n t vs) (b : t.2.1.1 = n) :
    ∃ x : Slip F (Fin n), Stack n (Rapid.push z t) (x::vs) ∧
      x.domain = group n z (pivot z) ∧ x.center.val = pivot z := by
  let i : Fin n := ⟨pivot z,(g.focus a).valid.trans_eq g.size⟩
  refine ⟨slip z i,?_,rfl,rfl⟩
  have y : Note n (merged z (Rapid.width z)) (slip z i) :=
    ⟨fun k => (focus_eq g k).symm,rfl,rfl,rfl,fun _ => rfl⟩
  have e : Rapid.push z t = Branched.Reduce.put n t vs.length (merged z (Rapid.width z)) := by
    simp only [Rapid.push,addLine,Branched.Reduce.put,b,r.1]
  rw [e]; exact place r.2 y

end

/-! Every active axis belongs to a recorded root of exactly its present class. Deferring a sibling leaves every other class unchanged. -/
section
open Splitter (live on_list leaving tail_live)

theorem group_tail (g : Rapid.Good n z) (m : j ≠ pivot z) :
    group n (tail z) j = group n z j := by
  ext i
  change (i.val ∈ live n (tail z) ∧ z.1.2.1 i.val = j) ↔ _
  rw [tail_live g,mem_filter]
  exact ⟨fun u => ⟨u.1.1,u.2⟩,fun u => ⟨⟨u.1,fun t => m (u.2.symm.trans t)⟩,u.2⟩⟩

theorem Route.first (u : Route n e z xs) (g : Rapid.Good n z) (h : i.val ∈ live n z) :
    ∃ b ∈ xs, b.1 = group n z (z.1.2.1 i.val) ∧ b.2.val = z.1.2.1 i.val := by
  induction u with
  | @nil z _ a =>
    have m : 0 < (z.2.2 i.val).2.1 := of_decide_eq_true (on_list.mp h).2
    exact False.elim (m.ne' (Balance.all_empty g a i))
  | @node z e b xs ys a m j u v x y =>
    by_cases k : z.1.2.1 i.val = pivot z
    · rw [k];exact ⟨b,by simp,m,j⟩
    have q : i.val ∈ live n (tail z) := by rw [tail_live g];exact mem_filter.mpr ⟨h,k⟩
    obtain ⟨c,t,c₁,c₂⟩ := y (g.opened a).2.1 q
    exact ⟨c,List.mem_append_left _ t,c₁.trans (group_tail g k),c₂⟩

theorem Route.point (u : Route n e z xs) (g : Rapid.Good n z) (h : i.val ∈ live n z) :
    ∃ b ∈ xs, i ∈ b.1 ∧ b.1 = group n z (z.1.2.1 i.val) ∧ b.2.val = z.1.2.1 i.val := by
  obtain ⟨b,y,r,t⟩ := u.first g h
  exact ⟨b,y,by rw [r]; exact ⟨h,rfl⟩,r,t⟩

end

/-! On a broad support, each lost row reduces the potential by two. At a fixed row set a pivot change is possible only from the false side to the true side. -/
def grade (lit : Mem Bool) (L : Set (Fin n)) (j : ℕ) : ℕ :=
  if Tiny L then 0 else 2*(Bands.rows (colors n lit) L).card + if lit j then 1 else 2

theorem grade_le (lit : Mem Bool) (L : Set (Fin n)) (j : ℕ) :
    grade lit L j ≤ 2*(rowSet n lit).card+2 := by
  have w : Bands.rows (colors n lit) L ⊆ rowSet n lit :=
    fun i d => mem_filter.mpr ⟨mem_univ _,(in_rows.mp d).2⟩
  have v := card_le_card w
  unfold grade;split_ifs <;> omega

theorem grade_pos (h : ¬ Tiny L) : 0 < grade lit L j := by
  unfold grade;split_ifs <;> omega

theorem monotone_grade (g : Bands.below (colors n lit) c b.1 b.2)
    (p : c.2 ∈ c.1) :
    grade lit c.1 c.2.val ≤ grade lit b.1 b.2.val ∧
      (¬ Tiny b.1 → b.2.val ≠ c.2.val → grade lit c.1 c.2.val < grade lit b.1 b.2.val) := by
  by_cases m : Tiny c.1
  · rw [grade,ite_eq_left m]
    exact ⟨Nat.zero_le _,fun y _ => grade_pos y⟩
  have r : ¬ Tiny b.1 := fun y => m (Balance.included y p g.1)
  simp only [grade,ite_eq_right m,ite_eq_right r]
  have s : Bands.rows (colors n lit) c.1 ⊆ Bands.rows (colors n lit) b.1 := rows_sub g.1
  by_cases y : (Bands.rows (colors n lit) b.1).card ≤ (Bands.rows (colors n lit) c.1).card
  · have e := eq_of_subset_of_card_le s y
    rcases g.2 (wide_of_shape p m) (agree_rows e.symm) with d|⟨x,t⟩
    · simp [e,d]
    change lit c.2.val = true at x
    change lit b.2.val = false at t
    rw [e,ite_eq_left x,ite_eq_right (Bool.eq_false_iff.mp t)]
    omega
  split_ifs <;> omega

/-! An axis staying in the same class spends no credit. A switch or expiration spends at least one unit on a broad support. -/
section
open Splitter (live leaving)

def credit (lit : Mem Bool) (z : Layer F) (i : Fin n) :=
  if i.val ∈ live n z then grade lit (group n z (z.1.2.1 i.val)) (z.1.2.1 i.val) else 0

def lost (n : ℕ) (z : Layer F) (i : Fin n) := if i.val ∈ leaving n z then 1 else 0

def extra (b : Bands.Stamp n) (i : Fin n) := if Tiny b.1 ∧ i ∈ b.1 then 1 else 0

theorem at_stamp (v : i ∈ b.1) (m : b.1 = group n z (pivot z)) (j : b.2.val = pivot z)
    (lit : Mem Bool) : credit lit z i = grade lit b.1 b.2.val := by
  obtain ⟨p,t⟩ := (show i ∈ group n z (pivot z) by rwa [← m])
  rw [credit,ite_eq_left p,t,← m,j]

theorem hit (g : Rapid.Good n z) (a : pending z = true)
    (m : b.1 = group n z (pivot z)) (j : b.2.val = pivot z)
    (u : Route n e (Splitter.descend z) xs)
    (f : Ribbon (colors n lit) L (b::xs)) (p : i ∈ b.1) :
    credit lit (Splitter.descend z) i + lost n z i ≤ credit lit z i + extra b i := by
  rw [at_stamp p m j lit,lost,extra,credit]
  by_cases w : i.val ∈ live n (Splitter.descend z)
  · rw [ite_eq_left w]
    obtain ⟨c,t,y,d,q⟩ := u.point (g.saves a).1.inside w
    have r : [b,c].Sublist (b::xs) := .cons_cons _ (List.singleton_sublist.mpr t)
    have l := f.pair r p y
    have h := (f.inside (List.mem_cons_of_mem _ t)).1
    obtain ⟨s,k⟩ := monotone_grade l h
    rw [← d,← q]
    by_cases e : i.val ∈ leaving n z
    · rw [ite_eq_left e]
      by_cases x : Tiny b.1
      · rw [ite_eq_left (And.intro x p)];omega
      have y := (Splitter.leaves.mp e).2.1
      have z' : b.2.val ≠ c.2.val := by
        intro v
        exact (Splitter.still_in g a i.isLt y).mp ⟨w,q.symm.trans (v.symm.trans j)⟩ e
      exact (k x z').trans_le (Nat.le_add_right ..)
    rw [ite_eq_right e,add_zero];exact s.trans (Nat.le_add_right ..)
  rw [ite_eq_right w,zero_add]
  by_cases x : Tiny b.1
  · rw [ite_eq_left (And.intro x p)]
    split <;> omega
  have y : 0 < grade lit b.1 b.2.val := grade_pos x
  split_ifs <;> omega

end

/-! An untouched class is transferred to the sibling with all its credit. No credit is duplicated between calls. -/
section
open Splitter (live leaving tail_live)

theorem point (g : Rapid.Good n z) (a : pending z = true)
    (m : b.1 = group n z (pivot z)) (j : b.2.val = pivot z)
    (u : Route n e (Splitter.descend z) xs)
    (f : Ribbon (colors n lit) L (b::xs)) (i : Fin n) :
    credit lit (Splitter.descend z) i + credit lit (tail z) i + lost n z i ≤
      credit lit z i + extra b i := by
  by_cases r : i ∈ b.1
  · have p := hit g a m j u f r
    have h := (show i ∈ group n z (pivot z) by rwa [← m]).2
    have t : i.val ∉ live n (tail z) := by simp [tail_live g,h]
    rw [show credit lit (tail z) i = 0 by rw [credit,ite_eq_right t],add_zero]
    exact p
  have h : band z i.val ≠ true := fun y => r (by rw [m];exact (focus_eq g i).mpr y)
  have t : i.val ∉ live n (Splitter.descend z) := fun e => h (Splitter.from_band g e)
  have v : i.val ∉ leaving n z := fun y => h (Splitter.leaves.mp y).2.1
  have l : credit lit (tail z) i = credit lit z i := by
    change (if i.val ∈ live n (tail z) then
      grade lit (group n (tail z) (z.1.2.1 i.val)) (z.1.2.1 i.val) else 0) = _
    rw [tail_live g,credit]
    by_cases y : i.val ∈ live n z
    · have e : z.1.2.1 i.val ≠ pivot z := fun w => r (by rw [m];exact ⟨y,w⟩)
      simp [y,e,group_tail g e]
    simp [y]
  rw [l,lost,ite_eq_right v,add_zero,show credit lit (Splitter.descend z) i = 0 by
    rw [credit,ite_eq_right t],zero_add]
  exact Nat.le_add_right ..

end

/-! The loss indicators count the exact number of moved axes. Exceptional charges total at most two per small record. -/
section
open Splitter (live leaving)

def reserve (n : ℕ) (lit : Mem Bool) (z : Layer F) := ∑ i : Fin n, credit lit z i

theorem upper (n : ℕ) (lit : Mem Bool) (z : Layer F) :
    reserve n lit z ≤ n*(2*(rowSet n lit).card+2) := by
  have h (i : Fin n) : credit lit z i ≤ 2*(rowSet n lit).card+2 := by
    rw [credit]; split
    · exact grade_le ..
    exact Nat.zero_le _
  simpa [reserve] using (Finset.sum_le_sum (s:=univ) fun i _ => h i)

theorem spent (n : ℕ) (z : Layer F) :
    ∑ i : Fin n, lost n z i = (leaving n z).card := by
  have v : (range n).filter (fun i => i ∈ leaving n z) = leaving n z := by
    ext i
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp (fun y => (Splitter.leaves.mp y).1)
  have r := Fin.sum_univ_eq_sum_range (fun i => if i ∈ leaving n z then (1:ℕ) else 0) n
  unfold lost
  rw [r,← sum_filter,v,sum_const,smul_eq_mul,mul_one]

theorem small (b : Bands.Stamp n) : ∑ i : Fin n, extra b i ≤ 2 := by
  by_cases v : Tiny b.1
  · obtain ⟨u,w,q⟩ := v
    have h (i : Fin n) : extra b i ≤ (if i = u then 1 else 0) + (if i = w then 1 else 0) := by
      simp only [extra,q,Set.mem_insert_iff,Set.mem_singleton_iff]
      split_ifs <;> omega
    have y := Finset.sum_le_sum (s:=univ) fun i _ => h i
    simpa [sum_add_distrib] using y
  simp [extra,v]

end

/-! The marked route has the exact length and shape of the folded raw archive, so its row inheritance follows from the original ribbon. -/
theorem emitted (g : Rapid.Good n z) (m : Roll.depth z < e)
    (p : t.2.1.1 = n) (w : Stack n t vs) :
    let u := (Rapid.walk e z t).1
    u.2.1.1 = n ∧ ∃ ws, Stack n u (ws++vs) ∧ Route n e z (ws.map Bands.stamp) := by
  induction e generalizing z t vs with
  | zero => omega
  | succ e ih =>
    cases a : pending z
    · rw [Rapid.done a]
      exact ⟨p,[],w,.nil a⟩
    obtain ⟨_,r,_,l,_⟩ := g.opened a
    have y := (g.saves a).1
    have b := y.smaller
    obtain ⟨f,xs,bx,rx⟩ := ih y.inside (by omega) p w
    obtain ⟨x,s,h,d⟩ := appended g a bx f
    obtain ⟨q,ys,by',ry⟩ := ih r (by omega)
      (t:=Rapid.push z (Rapid.walk e (Splitter.descend z) t).1) f s
    rw [Rapid.step a]
    refine ⟨q,ys++x::xs,?_,?_⟩
    · rw [List.append_assoc,List.cons_append];exact by'
    rw [List.map_append,List.map_cons];exact .node a h d rx ry

theorem output (g : Rapid.Good n z)
    (h : Branched.Organized (colors n lit) (Collect.extract z)) :
    ∃ L xs, Route n (Roll.depth z+1) z xs ∧ Ribbon (colors n lit) L xs ∧
      xs.length = (Rapid.extract z).1 := by
  obtain ⟨L,vs,r,b⟩ := h
  obtain ⟨_,ws,v,t⟩ := emitted g (Nat.lt_succ_self _) g.size
    (t:=start z) (vs:=[]) ⟨rfl,trivial⟩
  rw [List.append_nil] at v
  change Stack n (Rapid.extract z) ws at v
  have x := Branched.Reduce.stack r.2 r.1
  rw [← g.same,Splitter.already g] at x
  have e := Bands.same_shape x.2 v.2 (x.1.symm.trans v.1)
  have p := b.sub (Balance.subfold vs)
  rw [e] at p
  exact ⟨L,_,t,p,(List.length_map _).trans v.1.symm⟩

/-! The number of directory events is bounded by the number of axes times the row count, plus two per actual record. -/
section
open Splitter (changes leaving)

theorem debit (g : Rapid.Good n z) (a : pending z = true)
    (m : b.1 = group n z (pivot z)) (j : b.2.val = pivot z)
    (u : Route n e (Splitter.descend z) xs) (f : Ribbon (colors n lit) L (b::xs)) :
    reserve n lit (Splitter.descend z) + reserve n lit (tail z) + (leaving n z).card ≤
      reserve n lit z + 2 := by
  have t := Finset.sum_le_sum (s:=univ) fun i _ => point g a m j u f i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,spent] at t
  exact t.trans (Nat.add_le_add_left (small b) _)

theorem Route.account (u : Route n e z xs) (g : Rapid.Good n z)
    (f : Ribbon (colors n lit) L xs) : changes n e z ≤ reserve n lit z + 2*xs.length := by
  induction u with
  | nil a => simp [changes,a]
  | @node z e b xs ys a m j u v x y =>
    have r : Ribbon (colors n lit) L (b::xs) := f.sub (List.sublist_append_right ..)
    have d := debit g a m j u r
    have w := x (g.saves a).1.inside (r.sub (List.sublist_cons_self ..))
    have t := y (g.opened a).2.1 (f.sub (List.sublist_append_left ..))
    rw [changes,ite_eq_left a,List.length_append,List.length_cons]
    omega

theorem total_events (g : Rapid.Good n z)
    (h : Branched.Organized (colors n lit) (Collect.extract z)) :
    changes n (Roll.depth z+1) z ≤ n*(2*(rowSet n lit).card+2) + 2*(Rapid.extract z).1 := by
  obtain ⟨L,xs,u,f,l⟩ := output g h
  rw [← l]
  exact (u.account g f).trans (Nat.add_le_add_right (upper ..) _)

end

end NR53.Phys.Reader.Collect.Traffic
