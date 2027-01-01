import PfaffianRecognition.Search

/-!
# Extracting a violated binary row

A nonzero evaluation can involve many matching terms. Deleting an edge and
forcing it partition the sum. At a conflict choose the nonzero part, so
at least one active edge disappears each time. The final support is a
single perfect matching. This uses the unnormalized formula at all points.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian
open BoundedRank
open scoped Classical

section Pick
variable {ι : Type} [Index ι] {p : ι → Bool} {i : ι}

def pick (p : ι → Bool) : Option ι :=
  Index.scan fun i => if p i then some i else none

lemma pick_none : pick p = none ↔ ∀ i, p i ≠ true := by
  rw [pick,Index.scan,List.findSome?_eq_none_iff]
  simp [Index.mem_enum]

lemma pick_some (h : pick p = some i) : p i = true := by
  unfold pick Index.scan at h
  obtain ⟨j,_,q⟩ := List.exists_of_findSome?_eq_some h
  split at q
  · cases q; assumption
  · contradiction
end Pick

variable {n m : ℕ} {F : Type} [Field F] {G : Graph n m} {u : Bits m}
  {x y : Point m F} {σ : Perm n} {e f : Fin m}

def force (G : Graph n m) (e : Fin m) (x : Point m F) : Point m F :=
  fun f => if Clash G e f then 0 else x f

lemma Perfect.conflict (p : Perfect G σ) (a : ¬ Uses G σ e) :
    ∃ f, Uses G σ f ∧ Clash G e f := by
  obtain ⟨f,t⟩ := p.2 (G e).1
  have ne : e ≠ f := fun eq => a (eq.symm ▸ p.used t)
  exact ⟨f,p.used t,Joins.common (Or.inl rfl) t ne⟩

lemma weight_force (h : Simple G) (p : Perfect G σ) (e : Fin m) (x : Point m F) :
    weight G σ (force G e x) = if Uses G σ e then weight G σ x else 0 := by
  split
  · rename_i a
    exact weight_eq h p fun f b => if_neg (p.disjoint h a b)
  · rename_i a
    obtain ⟨f,b,c⟩ := p.conflict a
    by_contra ne
    exact (weight_ne h p _).mp ne f b (if_pos c)

lemma partition [CharP F 2] (h : Simple G) (u : Bits m) (x : Point m F) (e : Fin m) :
    bad G u (erase e x) + bad G u (force G e x) = bad G u x := by
  rw [bad_eq h,bad_eq h,bad_eq h,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ a
  rw [← add_mul,weight_force h (mem_matchings.mp a),weight_erase h (mem_matchings.mp a)]
  split <;> simp

def conflicts (G : Graph n m) (x : Point m F) (p : Fin m × Fin m) : Bool :=
  decide (Clash G p.1 p.2 ∧ x p.1 ≠ 0 ∧ x p.2 ≠ 0)

def shrink (G : Graph n m) (u : Bits m) (x : Point m F) : Point m F :=
  (pick (conflicts G x)).elim x fun p =>
    if test G u (erase p.1 x) then erase p.1 x else force G p.1 x

def support (x : Point m F) : Finset (Fin m) := Finset.univ.filter (fun e => x e ≠ 0)

@[simp] lemma mem_support : e ∈ support x ↔ x e ≠ 0 := by simp [support]

private lemma drop (a : x e ≠ 0) (b : y e = 0) (c : ∀ f, x f = 0 → y f = 0) :
    (support y).card < (support x).card := by
  apply Finset.card_lt_card
  constructor
  · intro f t
    exact mem_support.mpr fun z => mem_support.mp t (c _ z)
  · exact fun t => mem_support.mp (t (mem_support.mpr a)) b

theorem shrink_progress [CharP F 2] (h : Simple G) (a : bad G u x ≠ 0)
    {p : Fin m × Fin m} (b : pick (conflicts G x) = some p) :
    bad G u (shrink G u x) ≠ 0 ∧
      (support (shrink G u x)).card < (support x).card := by
  have d := pick_some b
  simp only [conflicts,decide_eq_true_eq] at d
  rw [shrink,b,Option.elim_some]
  split
  · rename_i ok
    exact ⟨(test_iff _ _ _).mp ok,drop d.2.1 (if_pos rfl) fun f z => by simp [erase,z]⟩
  · rename_i no
    have z := not_ne_iff.mp (mt (test_iff _ _ _).mpr no)
    refine ⟨?_,drop d.2.2 (if_pos d.1) fun f w => by simp [force,w]⟩
    rwa [← partition h u x p.1,z,zero_add] at a

theorem shrink_iterate [CharP F 2] (h : Simple G) (k : ℕ) (a : bad G u x ≠ 0)
    (room : (support x).card ≤ k) :
    let y := (shrink G u)^[k] x
    bad G u y ≠ 0 ∧ pick (conflicts G y) = none := by
  induction k generalizing x with
  | zero =>
    refine ⟨a,?_⟩
    change pick (conflicts G x) = none
    apply pick_none.mpr
    intro p b
    have z := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero room)
    have ne := (of_decide_eq_true b).2.1
    have mem := mem_support.mpr ne
    simp [z] at mem
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases b : pick (conflicts G x) with
    | some p =>
      obtain ⟨c,d⟩ := shrink_progress h a b
      exact ih c (by omega)
    | none =>
      have fix : shrink G u x = x := by rw [shrink,b,Option.elim_none]
      rw [fix,Function.iterate_fixed fix]
      exact ⟨a,b⟩

def normalize (x : Point m F) : Point m F :=
  fun e => if decide (x e = 0) then 0 else 1

def isolate (G : Graph n m) (u : Bits m) (x : Point m F) : Point m F :=
  normalize ((shrink G u)^[m] x)

lemma normalized (h : Simple G) (p : Perfect G σ) (a : weight G σ x ≠ 0)
    (b : pick (conflicts G x) = none) : normalize x = mask G σ := by
  have ne := (weight_ne h p x).mp a
  funext e
  by_cases c : Uses G σ e
  · simp [normalize,mask,c,ne e c]
  · obtain ⟨f,d,k⟩ := p.conflict c
    have z : x e = 0 := by
      by_contra q
      exact pick_none.mp b (e,f) (decide_eq_true ⟨k,q,ne f d⟩)
    simp [normalize,mask,c,z]

theorem isolate_ok [CharP F 2] (h : Simple G) (a : bad G u x ≠ 0) :
    ∃ σ, Perfect G σ ∧ residual G σ u ≠ 0 ∧ isolate G u x = mask G σ := by
  obtain ⟨b,c⟩ := shrink_iterate h m a (by simpa using (support x).card_le_univ)
  obtain ⟨σ,p,r,q⟩ := bad_support h b
  exact ⟨σ,p,q,normalized h p r c⟩

end Pfaffian
