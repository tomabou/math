import GMP.Time.Search.MiniRanked

/-!
# Why mutual reservations suffice on every prefix
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Local

namespace Phase

def now (b : System) (s : Phase) : Rel :=
  fun i j => s.pending b i j ∧ b.date i j = b.day

structure Timely (b : System) (s : Phase) : Prop where
  flags : ∀ {i j}, i < b.k → j < b.k → (s.due i j ↔ s.issued i j ∧ b.date i j = b.day)
  later : ∀ {i j}, i < b.k → j < b.k → s.pending b i j → b.day ≤ b.date i j

variable {b : System} {s : Phase} {x y : ℕ}

theorem Timely.active (u : s.Timely b) (a : x < b.k) (d : y < b.k)
    (p : s.today b x y) : s.now b x y :=
  ⟨p.1,((u.flags a d).mp p.2).2⟩

theorem Timely.mutual (u : s.Timely b) (g : b.Ranked) (a : x < b.k) (d : y < b.k)
    (f : earliest b.k (s.now b) b.keys b.keys x y) : s.reciprocal b x y := by
  have r := f.1.1.1
  have e := f.1.1.2
  refine ⟨⟨r,?_⟩,r,?_⟩
  · intro j hj p o
    have le : b.date x j ≤ b.date x y :=
      Nat.add_le_add_left (g.lower p.1 r.1 ((System.lowOrder p.1 r.1).mp o).le) _
    exact f.1.2 _ hj ⟨p,le_antisymm (le.trans e.le) (u.later a hj p)⟩ o
  intro i hi p o
  have le : b.date i y ≤ b.date x y :=
    Nat.add_le_add_right (g.higher p.1 r.1 ((System.highOrder p.1 r.1).mp o).le) _
  exact f.2 _ hi _ d ⟨p,le_antisymm (le.trans e.le) (u.later hi d p)⟩ o

theorem Timely.retained (u : s.Timely b) (g : b.Ranked) (c : s.closed b)
    (a : x < b.k) (d : y < b.k) (f : earliest b.k (s.now b) b.keys b.keys x y) :
    s.today b x y := by
  refine ⟨f.1.1.1,(u.flags a d).mpr ⟨?_,f.1.1.2⟩⟩
  by_contra m
  exact c ⟨_,a,_,d,u.mutual g a d f,m⟩

theorem Timely.complete (u : s.Timely b) (g : b.Ranked) (stop : s.done b) :
    ¬ anyR b.k (s.now b) := by
  intro e
  have p := b.order (R:=s.now b) (fun _ _ h => h.1.1)
  obtain ⟨i,hi,j,hj,t⟩ := e.earliest p.1 p.2
  exact stop.2 ⟨_,hi,_,hj,u.retained g stop.1 hi hj t⟩

theorem Timely.first (u : s.Timely b) (g : b.Ranked) (c : s.closed b)
    (a : x < b.k) (d : y < b.k) (f : s.first b x y) : b.minimal (s.now b) x y := by
  have h := u.active a d f.1.1
  have some : anyR b.k (s.now b) := ⟨_,a,_,d,h⟩
  have p : b.Present (s.now b) := fun _ _ v => v.1.1
  have t := b.order p
  obtain ⟨i,hi,j,hj,q⟩ := some.earliest t.1 t.2
  have kept := u.retained g c hi hj q
  have le := (g.minimal (R:=s.today b) (fun _ _ v => v.1.1) f).2 _ hi _ hj kept
  exact ⟨h,fun _ r _ w v => le.trans ((g.minimal p q).2 _ r _ w v)⟩

end Phase

end Local

end GMP.Search.Mini

