import FastLDMI.Arms.DNS.Expense
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Ordinary path transitions -/

variable {G : Gauge V} {P Q : Pin V} {l r : List V}
    {p q : Option V} {T : Seg V}
variable {D : Operations V} {xs : List V} {r₀ : Pulse V}
variable {C F : Cells V} {w : List V} {E : V → Status V}
variable {A A' : Search V} {v : Status V}
namespace Search


theorem Ok.skip (g : Ok h B G xs k A) (a : A.path = []) (p : A.rest = x :: r)
    (q : A.slots (A.cells.name x) = none) :
    Next h B G xs k A (A.edit (A.cells.name x) none r []) tick := by
  have d := g.members
  rw [p] at d
  have h := d _ List.mem_cons_self
  have y := g.ground.lead h
  have s := (g.localize h).sound
  rw [q] at s
  refine edited (g.edit y s ?_ ?_ ?_ ?_ .nil ?_) y.1 ?_ ?_
  · simp [onPath,touches]
  · simp
  · exact fun _ z => d _ (List.mem_cons_of_mem _ z)
  · rw [p];intro j m e
    exact (List.mem_cons.mp m).resolve_left (fun w => e (congrArg _ w))
  · simp [a]
  · rw [p,q,List.length_cons];omega
  rw [p,q,List.length_cons];have := tick_le;omega

theorem Ok.start (g : Ok h B G xs k A) (a : A.path = []) (p : A.rest = x :: r)
    (q : A.slots (A.cells.name x) = some ⟨P,false⟩) :
    Next h B G xs k A (A.edit (A.cells.name x) (some ⟨P,true⟩) r [x]) tick := by
  have d := g.members
  rw [p] at d
  have h := d _ List.mem_cons_self
  have y := g.ground.lead h
  have s : Sound _ _ _ _ (some (⟨P,true⟩ : Slot V)) := g.pin h q
  refine edited (g.edit y s ?_ ?_ ?_ ?_ (.cons h (by simp) .nil) ?_) y.1 ?_ ?_
  · simp [onPath,touches]
  · simp
  · exact fun _ z => d _ (List.mem_cons_of_mem _ z)
  · rw [p];intro j m e
    exact (List.mem_cons.mp m).resolve_left (fun w => e (congrArg _ w))
  · intro j e; simp [a,touches,Ne.symm e]
  · simp [q,p,weight];omega
  simp [p,q,price,liveFee,weight];have := tick_le;omega

theorem Ok.push (g : Ok h B G xs k A) (a : A.path = x :: l)
    (hi : i ∈ G.space) (f : G.forces x i) (q : A.slots (A.cells.name i) = some ⟨P,false⟩) :
    Next h B G xs k A
      (A.edit (A.cells.name i) (some ⟨P,true⟩) A.rest (i :: x :: l)) tick := by
  have t := g.trail
  have u : ¬ touches A.cells A.path (A.cells.name i) := by
    intro m
    have v := (g.localize hi).active.mpr m
    simp [q,onPath] at v
  rw [a] at t u
  have y := g.ground.lead hi
  have s : Sound _ _ _ _ (some (⟨P,true⟩ : Slot V)) := g.pin hi q
  refine replaced (g.edit y s ?_ ?_ g.members (fun _ w _ => w) (t.push hi f u) ?_) y.1 ?_ ?_
  · simp [onPath,touches_cons]
  · simp
  · intro j v;simp only [a,touches_cons,Ne.symm v,false_or]
  · simp [q,weight]
  simp [q,price,liveFee,weight];have := tick_le;omega

theorem Ok.drop (g : Ok h B G xs k A) (a : A.path = x :: l)
    (q : A.slots (A.cells.name x) = some ⟨⟨p,i :: r⟩,true⟩)
    (e : A.cells.name i = A.cells.name x) :
    Next h B G xs k A
      (A.edit (A.cells.name x) (some ⟨⟨p,r⟩,true⟩) A.rest A.path) tick := by
  have t := g.trail
  rw [a] at t
  have y := g.ground.lead t.head
  have z := g.pin t.head q
  have u := (z.forced (g.own t.head)).1
  have s : Sound _ _ _ _ (some (⟨⟨p,r⟩,true⟩ : Slot V)) := z.pop (g.ground.mem.mpr ⟨u,e⟩)
  refine replaced (g.edit y s ?_ ?_ g.members (fun _ w _ => w) g.trail ?_) y.1 ?_ ?_
  · simp [a,onPath,touches_cons]
  · simp
  · simp
  · simp [q,weight]
  simp [q,price,liveFee,weight];have := tick_le;omega

theorem Ok.kill (g : Ok h B G xs k A) (a : A.path = x :: l) (z : G.excluded x) :
    Next h B G xs k A (A.edit (A.cells.name x) none A.rest l) tick := by
  have t := g.trail
  rw [a] at t
  have y := g.ground.lead t.head
  obtain ⟨P,q⟩ := g.entered (show x ∈ A.path by simp [a])
  have s := (g.pin t.head q).together.close (g.own t.head) z
  refine replaced (g.edit y s ?_ ?_ g.members (fun _ w _ => w) t.tail ?_) y.1 ?_ ?_
  · simp [onPath,t.clear]
  · simp
  · intro j v;simp [a,touches_cons,Ne.symm v]
  · simp [q,weight]
  simp [q,price,liveFee,weight];have := tick_le;omega

theorem Ok.follow (g : Ok h B G xs k A) (i₀ : i ∈ G.space)
    (r : A.slots (A.cells.name i) = none) (f : G.forces x i) : G.excluded x := by
  have y := (g.localize i₀).sound
  rw [r] at y
  exact f.excluded (y i (g.own i₀))

theorem Ok.total (g : Ok h B G xs k A) (d : Supplies h B G xs k D) (q : x ∈ G.space)
    (p : G.space.card ≤ (A.cells.cell (A.cells.name x)).length) : G.excluded x := by
  intro u a z
  obtain ⟨w,y⟩ := d.proper _ a
  apply y
  have n : (A.cells.cell (A.cells.name x)).toFinset = G.space := by
    apply eq_of_subset_of_card_le
    · exact fun j v => (g.ground.mem.mp (List.mem_toFinset.mp v)).1
    rw [List.toFinset_card_of_nodup (g.ground.nodup _)]
    exact p
  intro i v
  exact g.relay q v (g.ground.mem.mp (List.mem_toFinset.mp (n.symm ▸ v))).2.symm u a z

theorem Ok.exhausted (g : Ok h B G xs k A) (d : Supplies h B G xs k D)
    (p : A.rest = []) (r : A.path = []) :
    ∀ u, G.accept u → ¬ u.Nonempty := by
  rintro u a ⟨x,v⟩
  have q := (d.proper u a).1 v
  have t := g.localize q
  cases b : A.slots (A.cells.name x) with
  | none => exact g.follow q b (.refl _ _) u a v
  | some y =>
    rcases y with ⟨P,_|_⟩
    · have m := t.waiting P b x (g.own q)
      simp [p] at m
    have m := t.active.mp (by rw [b];rfl)
    simp [r,touches] at m

end Search

end FastLDMI.Arms.DNS
