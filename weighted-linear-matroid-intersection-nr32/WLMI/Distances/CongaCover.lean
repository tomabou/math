import WLMI.Distances.NearCode

/-!
# Persistent candidate lists for incremental closest pairs

When an available blue point y is picked by x, its cell stores both x
and the best incoming edge to y from the entire block. There is no need
to remove red points locally. They never leave the global set.
-/
noncomputable section
namespace WLMI.Conga
open Function Near Delay LV
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}

abbrev Red (K X : Type) (d : ℕ) := Site K d × X
abbrev Bag (K X : Type) (d b : ℕ) := Fin b → Option (Red K X d)
abbrev Hit (K X : Type) (d m : ℕ) := Key × Red K X d × Fin m
abbrev Cell (K X : Type) (d m : ℕ) := Option (Red K X d × Hit K X d m)
abbrev Book (K X : Type) (d m : ℕ) := Fin m → Cell K X d m

def present (a : Bag K X d b) (x : Red K X d) := ∃ i, a i = some x
def sites (a : Bag K X d b) (i : Fin b) : Site K d := ((a i).map Prod.fst).getD (0,0)

def cost (g : Cloud K d m) (x : Red K X d) (j : Fin m) := x.1.1 + (g j).1
def live (g : Cloud K d m) (v : Flags m) (x : Red K X d) (j : Fin m) :=
  nextTo g v x.1.2 j

def Valid (g : Cloud K d m) (v : Flags m) (P : Red K X d → Prop) (u : Hit K X d m) :=
  P u.2.1 ∧ live g v u.2.1 u.2.2 ∧ u.1 = cost g u.2.1 u.2.2

def Covers (g : Cloud K d m) (t : Book K X d m) (x : Red K X d) (j : Fin m) :=
  ∃ k p u, t k = some (p,u) ∧ (k = j ∨ p = x) ∧ u.1 ≤ cost g x j

def Strong (g : Cloud K d m) (v : Flags m) (a : Bag K X d b) (t : Book K X d m) :=
  ∀ k p u, t k = some (p,u) →
    present a p ∧ Valid g v (present a) u ∧ u.2.2 = k ∧
      ∀ x, present a x → live g v x k → u.1 ≤ cost g x k

def free (v : Flags m) (t : Book K X d m) (j : Fin m) :=
  if (t j).isSome then false else v j

def fill (t : Book K X d m) (g : Cloud K d m) (x : Red K X d) (j : Fin m) (y : Red K X d) :=
  update t j (some (x,cost g y j,y,j))

def incoming (a : Bag K X d b) (y : Vec K d) :=
  (nearest (sites a) (openSet b) y).bind a

def assign (g : Cloud K d m) (v : Flags m) (a : Bag K X d b)
    (t : Book K X d m) (x : Red K X d) : Book K X d m :=
  match nearest g (free v t) x.1.2 with
  | none => t
  | some j => fill t g x j ((incoming a (g j).2).getD x)

def put (g : Cloud K d m) (v : Flags m) (a : Bag K X d b) (i : Fin b) (t : Book K X d m) :=
  match a i with
  | none => t
  | some x => assign g v a t x

def write (g : Cloud K d m) (v : Flags m) (a : Bag K X d b) :=
  (List.finRange b).foldr (put g v a) (fun _ => none)

variable {g : Cloud K d m} {v : Flags m} {a : Bag K X d b} {x : Red K X d}
  {t₀ : Book K X d m} {i j : Fin m}

theorem enters (hx : present a x) (hj : live g v x j) :
    ∃ y, incoming a (g j).2 = some y ∧ present a y ∧ live g v y j ∧
      ∀ z, present a z → live g v z j → cost g y j ≤ cost g z j := by
  have ha (z : Red K X d) (k : Fin b) (hk : a k = some z) (hz : live g v z j) :
      nextTo (sites a) (openSet b) (g j).2 k := by
    refine ⟨rfl,?_⟩
    simpa [sites,hk,dotProduct_comm (g j).2] using hz.2
  unfold incoming
  cases he : nearest (sites a) (openSet b) (g j).2 with
  | none =>
    obtain ⟨k,hk⟩ := hx
    exact False.elim (missing he k (ha _ _ hk hj))
  | some k =>
    obtain ⟨h₁,h₂⟩ := found he
    have hs := h₁.2
    cases hk : a k with
    | none => simp [sites,hk] at hs
    | some y =>
      refine ⟨y,hk,⟨k,hk⟩,⟨hj.1,?_⟩,?_⟩
      · simpa [sites,hk,dotProduct_comm (g j).2] using hs
      · rintro z ⟨s,ht⟩ hz
        have hh := h₂ s (ha z s ht hz)
        simp only [sites,hk,ht,Option.map_some,Option.getD_some] at hh
        exact add_le_add_left hh _

omit [Field K] in
theorem free_iff : free v t₀ j = true ↔ v j = true ∧ t₀ j = none := by
  cases he : t₀ j <;> simp [free,he]

omit [Field K] in
theorem free_fill (v : Flags m) (t : Book K X d m) (g : Cloud K d m)
    (x : Red K X d) (j : Fin m) (y : Red K X d) :
    free v (fill t g x j y) = drop (free v t) j := by
  funext i
  by_cases hi : i = j <;> simp [free,fill,drop,hi]

end WLMI.Conga
end

/-! # Why each blue deletion can displace only one red point in a block -/
noncomputable section
namespace WLMI.Conga
open Function Near Delay LV
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}
variable {g : Cloud K d m} {v : Flags m} {a : Bag K X d b} {x : Red K X d}
  {t₀ t₁ : Book K X d m} {i j : Fin m} {P : Red K X d → Prop}

def Extends (t₀ t₁ : Book K X d m) :=
  ∀ k p u, t₀ k = some (p,u) → t₁ k = some (p,u)

omit [Field K] in
theorem Covers.more (hc : Covers g t₀ x i) (he : Extends t₀ t₁) :
    Covers g t₁ x i := by
  obtain ⟨j,p,u,hj,h⟩ := hc
  exact ⟨j,p,u,he j p u hj,h⟩

theorem assign_ok (hs : Strong g v a t₀) (hx : present a x) :
    let t := assign g v a t₀ x
    Strong g v a t ∧ Extends t₀ t ∧ ∀ j, live g v x j → Covers g t x j := by
  have finished (j : Fin m) (hj : live g v x j) (ht : t₀ j ≠ none) :
      Covers g t₀ x j := by
    obtain ⟨⟨p,u⟩,he⟩ := Option.ne_none_iff_exists'.mp ht
    exact ⟨j,p,u,he,.inl rfl,(hs j p u he).2.2.2 x hx hj⟩
  unfold assign
  cases hq : nearest g (free v t₀) x.1.2 with
  | none =>
    refine ⟨hs,fun _ _ _ h => h,fun j hj => finished _ hj ?_⟩
    intro ht
    exact missing hq j ⟨free_iff.mpr ⟨hj.1,ht⟩,hj.2⟩
  | some j =>
    obtain ⟨⟨hf,hj⟩,hmin⟩ := found hq
    obtain ⟨hv,ht⟩ := free_iff.mp hf
    obtain ⟨y,hy,hp,hl,hb⟩ := enters hx (g := g) (v := v) (j := j) ⟨hv,hj⟩
    dsimp only
    rw [hy]
    have he : Extends t₀ (fill t₀ g x j y) := by
      intro k p u hk
      have hne : k ≠ j := by rintro rfl; rw [ht] at hk; contradiction
      simpa [fill,hne] using hk
    refine ⟨?_,he,?_⟩
    · intro k p u hk
      by_cases hn : k = j
      · subst k
        simp only [Option.getD_some,fill,update_self,Option.some.injEq,Prod.mk.injEq] at hk
        obtain ⟨rfl,rfl⟩ := hk
        exact ⟨hx,⟨hp,hl,rfl⟩,rfl,hb⟩
      · exact hs k p u (by simpa [fill,hn] using hk)
    · intro k hk
      by_cases h : t₀ k = none
      · have hh := hmin k ⟨free_iff.mpr ⟨hk.1,h⟩,hk.2⟩
        exact ⟨j,x,(cost g y j,y,j),by simp [fill],.inr rfl,
          (hb x hx ⟨hv,hj⟩).trans (add_le_add_right hh _)⟩
      · exact (finished _ hk h).more he

theorem write_ok (g : Cloud K d m) (v : Flags m) (a : Bag K X d b) :
    Strong g v a (write g v a) ∧
      ∀ x, present a x → ∀ j, live g v x j → Covers g (write g v a) x j := by
  have aux (s : List (Fin b)) :
      let t := s.foldr (put g v a) (fun _ => none)
      Strong g v a t ∧ ∀ i ∈ s, ∀ x, a i = some x → ∀ j, live g v x j → Covers g t x j := by
    induction s with
    | nil => exact ⟨fun _ _ _ h => by contradiction, by simp⟩
    | cons i s ih =>
      simp only [List.foldr_cons,put]
      cases hi : a i with
      | none =>
        refine ⟨ih.1,?_⟩
        intro k hk x hx
        exact ih.2 k ((List.mem_cons.mp hk).resolve_left (by rintro rfl; rw [hi] at hx; contradiction)) x hx
      | some x =>
        obtain ⟨hs,he,hc⟩ := assign_ok ih.1 ⟨i,hi⟩
        refine ⟨hs,?_⟩
        intro k hk y hy j hj
        rcases List.mem_cons.mp hk with rfl|hk
        · rw [hi] at hy; cases hy; exact hc _ hj
        · exact (ih.2 k hk y hy j hj).more he
  refine ⟨(aux _).1,?_⟩
  rintro x ⟨k,hk⟩
  exact (aux _).2 k (List.mem_finRange _) x hk

end WLMI.Conga
end
