import GMP.Time.Search.MiniCovered

/-!
# Extending local prefix connectivity by one successful union
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Local

def unseen (b : System) (R : Rel) : Rel :=
  fun i j => (b.edges i j ∧ ¬ R i j) ∧ b.date i j = b.day

variable {b : System} {R S T : Rel} {x y : ℕ} {l : List Signal}

theorem Output.prepend (h : Output b (joinR R x y) l T) (e : Equivalence R)
    (a : x < b.k) (d : y < b.k) (f : b.minimal (unseen b R) x y) :
    Output b R ((true,b.day,x,y)::l) T := by
  let ks := (true,b.day,x,y)::l
  have tail : Included (Offered b l) (Offered b ks) :=
    fun _ _ q => List.mem_cons_of_mem _ q
  have front : Offered b ks x y := List.mem_cons_self
  refine ⟨h.good,fun _ _ p => h.monotone _ _ (.inl p),?_,?_,?_,?_⟩
  · intro u v p
    rcases List.mem_cons.mp p with eq|q
    · have py : u = x ∧ v = y := by simpa using eq
      rw [py.1,py.2]
      exact h.monotone _ _ (.inr (.inl ⟨e.refl _,e.refl _⟩))
    exact h.emitted _ _ q
  · intro p m
    rcases List.mem_cons.mp m with rfl|q
    · exact ⟨a,d,f.1.1.1,f.1.2,fun _ => rfl⟩
    exact h.legal _ q
  · intro i hi j hj p t B E inc lead
    by_cases yes : R i j
    · exact inc _ _ yes
    have q : B x y := lead _ _ front (f.2 _ hi _ hj ⟨⟨p,yes⟩,t⟩)
    exact h.cover _ hi _ hj p t _ E (joinR.inside R x y E inc q)
      (fun _ _ out le => lead _ _ (tail _ _ out) le)
  intro B E inc out
  exact h.spans _ E (joinR.inside R x y E inc (out _ _ front)) (tail.trans out)

namespace Phase

variable {s t : Phase}

theorem Timely.join (u : s.Timely b) (x y : ℕ) : (s.join x y).Timely b :=
  ⟨u.flags,fun a d p => u.later a d ⟨p.1,fun q => p.2 (.inl q)⟩⟩

theorem Timely.reserve (u : s.Timely b) (x y : ℕ) : (s.reserve b x y).Timely b := by
  refine ⟨?_,u.later⟩
  intro i j a d
  by_cases h : b.date x y = b.day
  · simp only [Phase.reserve,ite_eq_left h,stampR,u.flags a d]
    constructor
    · rintro (⟨q,r⟩|⟨rfl,rfl⟩)
      · exact ⟨.inl q,r⟩
      exact ⟨.inr ⟨rfl,rfl⟩,h⟩
    rintro ⟨q|q,r⟩
    · exact .inl ⟨q,r⟩
    exact .inr q
  simp only [Phase.reserve,ite_eq_right h,stampR,u.flags a d]
  exact ⟨fun q => ⟨.inl q.1,q.2⟩,fun ⟨q,p⟩ =>
    ⟨q.resolve_right (by rintro ⟨rfl,rfl⟩; exact h p),p⟩⟩

end Phase

end Local

end GMP.Search.Mini

