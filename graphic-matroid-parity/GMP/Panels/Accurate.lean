import GMP.Panels.Board

/-!
# Numerical invariant for a descent

No field extension or formal direction occurs in the invariant. For
liveness one needs just the positions that participate in some route.
At a level with an active pivot the pairwise numerical certificate rules
out equal colors, by applying the invariant to the shorter route.
-/

namespace GMP.Panels.Board

open UMP.Root

variable {R : Type} {B : Board R} {u v : Front R} {i j a b : R} {d : ℕ}
  {xs : List (R × R)}

/-- Data needed for the private-entrance rule, apart from actual probes. -/
structure Guards (B : Board R) (u : Front R) : Prop where
  one : ∀ x p, B.forced x p → u.Forced x p
  mate : ∀ x p, B.forced x p → ∀ i j, B.Reach i j →
    (i = x → u.tint j = u.tint p) ∧ (j = x → u.tint i = u.tint p)

structure Accurate (B : Board R) (u : Front R) : Prop where
  level : ∀ i j, u.tint i = u.tint j → B.level i = B.level j
  source : ∀ i, B.level i = 0 → u.keep i = B.source i ∧ u.tint i = i
  live : ∀ i j xs, B.Route i j xs → u.keep i = true
  cert : Certified B.A u u
  guards : Guards B u

theorem Accurate.request (h : B.Accurate u) (r : B.Route i j xs) : u.Request i j := by
  induction r with
  | @leaf i j l q hi hj ne =>
    obtain ⟨pi,ti⟩ := h.source i l
    obtain ⟨pj,tj⟩ := h.source j q
    exact ⟨pi.trans hi,pj.trans hj,by rwa [ti,tj]⟩
  | @up i j a b xs cross tail ih =>
    have r : B.Route i j ((a,b)::xs) := .up cross tail
    have hi := h.live _ _ _ r
    have hj := h.live _ _ _ r.reverse
    obtain ⟨left,right⟩ := Cross.hits cross ih.1 ih.2.1
    exact ⟨hi,hj,fun eq => Cross.unrelated cross ih (h.cert i j hi hj eq left right)⟩

theorem Accurate.origins (h : B.Accurate u) (l : B.level i = 0)
    (r : B.level j = 0) (req : u.Request i j) : B.Route i j [] := by
  refine .leaf l r ?_ ?_ (fun e => req.2.2 (congrArg u.tint e))
  · exact (h.source _ l).1.symm.trans req.1
  · exact (h.source _ r).1.symm.trans req.2.1

theorem Accurate.not_possible (h : B.Accurate u) (bad : ¬ u.Request i j) :
    ¬ B.Possible i j := fun ⟨_,r⟩ => bad (h.request r)

theorem Accurate.appears (h : B.Accurate u) (pos : 0 < B.level i) (r : B.Route i j xs) :
    u.Hit (B.A i) := by
  cases r with
  | leaf zero => omega
  | up cross tail =>
    have req := h.request tail
    exact (Cross.hits cross req.1 req.2.1).1

theorem Accurate.empty (h : B.Accurate u) (pos : 0 < B.level i) (gone : u.Empty (B.A i))
    (r : B.Route a b xs) : a ≠ i := by
  rintro rfl
  obtain ⟨x,hx,nz⟩ := h.appears pos r
  exact nz (gone _ hx)

/-- A comparison affects only the level being attempted. -/
structure Local (B : Board R) (u v : Front R) (d : ℕ) : Prop where
  refines : u.Refines v
  away : ∀ x, B.level x ≠ d → v.keep x = u.keep x ∧ v.tint x = u.tint x

theorem Local.source (g : B.Local u v d) (pos : 0 < d) (h : B.Accurate u) :
    ∀ i, B.level i = 0 → v.keep i = B.source i ∧ v.tint i = i := by
  intro i hi
  obtain ⟨keep,tint⟩ := g.away i (by omega)
  rw [keep,tint]
  exact h.source _ hi

theorem Local.request (g : B.Local u v d) (hi : B.level i ≠ d) (hj : B.level j ≠ d)
    (req : u.Request i j) : v.Request i j := by
  obtain ⟨l,t⟩ := g.away i hi
  obtain ⟨r,f⟩ := g.away j hj
  simpa only [Front.Request,l,r,t,f] using req

variable [DecidableEq R]

theorem local_erase (B : Board R) (u : Front R) (i : R) :
    B.Local u (u.erase i) (B.level i) := by
  refine ⟨u.refines_erase i,?_⟩
  intro x hx
  exact ⟨ite_eq_right (fun e => hx (congrArg B.level e)),rfl⟩

theorem Guards.erase (h : B.Guards u) (i : R) : B.Guards (u.erase i) :=
  ⟨fun x p f => (h.one x p f).erase i,h.mate⟩

theorem Guards.join (h : B.Guards u) (g : B.Reach i j ∨ B.Reach j i) :
    B.Guards (u.join i j) := by
  have t := u.refines_join i j
  refine ⟨?_,?_⟩
  · intro x p f
    rcases g with g|g
    · exact (h.one x p f).join (h.mate _ _ f _ _ g).1 (h.mate _ _ f _ _ g).2
    · exact (h.one x p f).join (h.mate _ _ f _ _ g).2 (h.mate _ _ f _ _ g).1
  intro x p f a b reach
  obtain ⟨l,r⟩ := h.mate _ _ f _ _ reach
  exact ⟨fun eq => t.same _ _ (l eq),fun eq => t.same _ _ (r eq)⟩

theorem Accurate.erase (h : B.Accurate u) (pos : 0 < B.level i)
    (gone : u.Empty (B.A i)) : B.Accurate (u.erase i) := by
  refine ⟨h.level,(local_erase B u i).source pos h,?_,
    (h.cert.delete i).lower (u.refines_erase i),h.guards.erase i⟩
  intro a b xs r
  simpa only [Front.erase,ite_eq_right (h.empty pos gone r)] using h.live _ _ _ r

theorem Accurate.local_join (h : B.Accurate u) (eq : B.level i = B.level j) :
    B.Local u (u.join i j) (B.level i) := by
  refine ⟨u.refines_join i j,?_⟩
  intro x hx
  exact ⟨rfl,ite_eq_right (fun e => hx ((h.level x j e).trans eq.symm))⟩

theorem Accurate.level_join (h : B.Accurate u) (loc : B.level i = B.level j)
    (a b : R) (eq : (u.join i j).tint a = (u.join i j).tint b) :
    B.level a = B.level b := by
  rcases Front.join_tint eq with e|⟨l,r⟩
  · exact h.level _ _ e
  rcases l with l|l <;> rcases r with r|r <;> rw [h.level _ _ l,h.level _ _ r]
  exacts [loc,loc.symm]

variable [Fintype R]

theorem Accurate.local_balance (h : B.Accurate u) (eq : B.level i = B.level j) :
    B.Local u (u.balance i j) (B.level i) := by
  unfold Front.balance
  rcases u.oriented i j with e|e <;> rw [e]
  · exact h.local_join eq
  · rw [eq]
    exact h.local_join eq.symm

theorem Guards.balance (h : B.Guards u) (g : B.Reach i j ∨ B.Reach j i) :
    B.Guards (u.balance i j) := by
  unfold Front.balance
  rcases u.oriented i j with e|e <;> rw [e]
  · exact h.join g
  · exact h.join g.symm

theorem Accurate.balance (h : B.Accurate u) (pos : 0 < B.level i)
    (g : B.Reach i j ∨ B.Reach j i) (cert : Certified B.A u (u.join i j)) :
    B.Accurate (u.balance i j) := by
  have eq := g.elim Reach.level (fun z => z.level.symm)
  have localChange := h.local_balance eq
  refine ⟨fun a b e => h.level_join eq a b (u.balance_same e),
    localChange.source pos h,h.live,?_,h.guards.balance g⟩
  apply Certified.lower _ localChange.refines
  exact fun a b ha hb e => cert a b ha hb (u.balance_same e)

/-- A failure is local, strictly decreases mass, and forbids every
completion of the pair in the current board. -/
structure Failed (B : Board R) (u v : Front R) (i j : R) : Prop where
  accurate : B.Accurate v
  change : B.Local u v (B.level i)
  drop : v.mass < u.mass
  miss : ¬ B.Possible i j

theorem Failed.reverse (h : B.Failed u v i j) (eq : B.level i = B.level j) :
    B.Failed u v j i :=
  ⟨h.accurate,eq ▸ h.change,h.drop,fun ⟨_,r⟩ => h.miss ⟨_,r.reverse⟩⟩

theorem Accurate.delete (h : B.Accurate u) (req : u.Request i j)
    (pos : 0 < B.level i) (gone : u.Empty (B.A i)) : B.Failed u (u.erase i) i j :=
  ⟨h.erase pos gone,local_erase _ _ _,u.mass_erase _ req.1,
    fun ⟨_,r⟩ => h.empty pos gone r rfl⟩

theorem Accurate.merge (h : B.Accurate u) (req : u.Request i j)
    (pos : 0 < B.level i) (g : B.Reach i j ∨ B.Reach j i)
    (cert : Certified B.A u (u.join i j)) : B.Failed u (u.balance i j) i j := by
  have eq := g.elim Reach.level (fun z => z.level.symm)
  have ok := h.balance pos g cert
  refine ⟨ok,h.local_balance eq,u.balance_mass req.2.2,ok.not_possible ?_⟩
  intro r
  apply r.2.2
  unfold Front.balance
  rcases u.oriented i j with e|e <;> rw [e] <;> simp [Front.join,UMP.Root.merge]

end GMP.Panels.Board
