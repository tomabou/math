import FastLDMI.Blocking.Floor

/-!
Signed reference messages for every possible real selection. Only the
retained directions will be computed. In particular no part of the
implementation evaluates the exponential family in this definition.
-/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}


abbrev Family (T I R K : Type) := Finset I → V T I R → V T I R → K

def exposed (H : Finset (V T I R)) (x : V T I R) :=
  ¬(Aux x ∧ guardOf x ∈ H)

def clip [Zero K] (H : Finset (V T I R)) (v : V T I R → K) : V T I R → K := by
  classical exact fun x => if exposed H x then v x else 0

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem clip_eq [Zero K] (v : V T I R → K) (h : exposed H x) :
    clip H v x = v x := by classical exact if_pos h

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem clip_zero [Zero K] (v : V T I R → K) (h : ¬exposed H x) :
    clip H v x = 0 := by classical exact if_neg h

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem clip_ne [Zero K] {v : V T I R → K} (h : clip H v x ≠ 0) :
    exposed H x ∧ v x ≠ 0 := by
  have b : exposed H x := by_contra fun r => h (clip_zero v r)
  rw [clip_eq v b] at h
  exact ⟨b,h⟩

def shifted (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (s : Finset I) (x : V T I R) : ℤ := by
  classical exact if Aux x then F.level d x + 2*weight P s x else F.level d x

theorem shifted_tip (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (s : Finset I) (a : R) :
    shifted F d P s (tip a) = F.level d (tip a) + 2*weight P s (tip a) := by
  classical exact if_pos ⟨a,rfl⟩

theorem shifted_plain (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (s : Finset I) (n : ¬Aux x) : shifted F d P s x = F.level d x := by
  classical exact if_neg n

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}

variable {u : Family T I R K}


structure Rows (M : Mat (Axes T I) K) (F : Frozen T I R K) (d : ℕ)
    (P : Finset (Finset (V T I R))) (u : Family T I R K) : Prop
    extends Frontier M F d P where
  supports : ∀ ⦃x⦄, Awake P x → ∀ s i, u s x i ≠ 0 → i ∈ pocket P x
  plain : ∀ ⦃x⦄, Awake P x → ¬Aux x → ∀ s, u s x = basis x
  vacant : ∀ ⦃x⦄, Awake P x → ∀ s, weight P s x = 0 → Ray (u s x) (basis x)
  visible : ∀ ⦃x⦄, Awake P x → ∀ s, 0 < weight P s x → ∀ i, u s x i ≠ 0 → ¬Aux i
  location : ∀ ⦃x⦄, Awake P x → ∀ s i, u s x i ≠ 0 → F.level d i = shifted F d P s x
  depends : ∀ ⦃x⦄, Awake P x → ∀ s r, s ∩ crew P x = r ∩ crew P x → u s x = u r x

theorem Rows.first (v : F.Valid M d) (g : F.Grades d) :
    Rows M F d ∅ (fun _ => basis) := by
  have z (x : V T I R) (h : Aux x) (s : Finset I) : weight ∅ s x = 0 := by
    obtain ⟨a,rfl⟩ := h
    simp [weight,crew_tip (show ClearAt ∅ (tip (T:=T) (I:=I) a) by simp [ClearAt])]
  have e (x i : V T I R) (h : (basis x i:K) ≠ 0) : i = x := by simpa [basis] using h
  refine ⟨⟨v,g,by simp,by simp⟩,?_,fun _ _ _ _ => rfl,
    fun _ _ _ _ => Ray.refl _,?_,?_,fun _ _ _ _ _ => rfl⟩
  · intro x _ s i h
    rw [e x i h]
    exact pocket_self _ _
  · intro x _ s k i h a
    have b := z x (e x i h ▸ a) s
    exact k.ne' b
  intro x _ s i h
  rw [e x i h]
  by_cases a : Aux x
  · obtain ⟨j,rfl⟩ := a
    rw [shifted_tip,z _ ⟨j,rfl⟩]
    simp
  rw [shifted_plain _ _ _ _ a]

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem clip_test (H : Finset (V T I R)) (z v : V T I R → K) :
    test z (clip H v) = test (clip H z) v := by
  classical
  exact sum_congr rfl fun i _ => by unfold clip; split <;> simp

def answer (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (u : Family T I R K) (H : Finset (V T I R)) (s : Finset I) :=
  clip H (out (tightTable F d) (u s) (floorSet F P H ∅ s))

def renew (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (u : Family T I R K) (H : Finset (V T I R)) (a : R) : Family T I R K :=
  fun s => Function.update (u s) (tip a) (answer F d P u H s)

theorem answer_iff (v : F.Valid M d) (z : V T I R → K) :
    test z (answer F d P u H s) ≠ 0 ↔
      Dressed (tightTable F d) (u s) (floorSet F P H ∅ s) (some (clip H z)) := by
  rw [Dressed,observes_test (pull_alt (tight_alt v) _),answer,clip_test]
  rfl

theorem Focus.same_floor (f : Focus M F d P H) (h : ExistsCut F H)
    {r : Finset I} {t' : Finset T} (e : s ∩ realSet H = r ∩ realSet H) :
    floorSet F P H t s = floorSet F P H t' r := by
  have eq (i : I) (m : fst i ∈ H) : i ∈ s ↔ i ∈ r := by
    have a := Iff.of_eq (congrArg (fun U => i ∈ U) e)
    simpa only [mem_inter,real_mem,m,and_true] using a
  ext x
  rw [floor_mem,floor_mem]
  by_cases k : x ∈ H
  · simp only [k,and_true]
    apply and_congr_left'
    rcases x with z|((i|j)|(i|j))
    · exact False.elim ((h.proper f.valid).no_root _ k)
    · exact mem_fst.trans ((eq _ k).trans mem_fst.symm)
    · exact mem_bud.trans mem_bud.symm
    · exact mem_snd.trans ((eq _ ((f.node.real f.valid _).mpr k)).trans mem_snd.symm)
    exact mem_tip.trans mem_tip.symm
  simp [k]

theorem Focus.crew_merged (f : Focus M F d P H) (w : splits H a) :
    crew (insert H P) (tip a) = realSet H := by
  ext i
  rw [crew_mem,f.merged w.1,real_mem,f.node.real f.valid]

theorem Focus.crew_stays (f : Focus M F d P H) (m : x ∉ H) :
    crew (insert H P) x = crew P x := by rw [crew,crew,f.stays m]

theorem Rows.same (r : Rows M F d P u) (f : Focus M F d P H)
    (h : ExistsCut F H) {s' : Finset I} (e : s ∩ realSet H = s' ∩ realSet H) :
    answer F d P u H s = answer F d P u H s' := by
  have q : floorSet F P H ∅ s = floorSet F P H ∅ s' := f.same_floor h e
  have d' (i) (hi : i ∈ floorSet F P H ∅ s') : u s i = u s' i := by
    have p := f.crew_sub (floor_mem.mp hi).2.2
    refine r.depends (floor_mem.mp hi).2.1 _ _ ?_
    calc
      s ∩ crew P i = (s ∩ realSet H) ∩ crew P i := by rw [inter_assoc,inter_eq_right.mpr p]
      _ = s' ∩ crew P i := by rw [e,inter_assoc,inter_eq_right.mpr p]
  rw [answer,answer,q]
  apply congrArg (clip H)
  funext x
  refine sum_congr rfl fun i hi => ?_
  have pf := pf_congr (pull_alt (tight_alt r.valid) (u s))
    (pull_alt (tight_alt r.valid) (u s')) (s := (floorSet F P H ∅ s').erase i)
    (by intro j hj k hk; rw [pull,pull,d' j (mem_of_mem_erase hj),d' k (mem_of_mem_erase hk)])
  simp only [Pf.cof,Pf.del,hi,if_true,pf,d' i hi]

theorem Rows.inside (r : Rows M F d P u) (f : Focus M F d P H)
    (m : i ∈ floorSet F P H t s) (k : u s i j ≠ 0) : j ∈ H := by
  obtain ⟨_,a,b⟩ := floor_mem.mp m
  exact f.inside b (r.supports a _ _ k)

theorem Rows.bounded (r : Rows M F d P u) (f : Focus M F d P H) (s : Finset I) :
    Supp H (out (tightTable F d) (u s) (floorSet F P H ∅ s)) := by
  refine mix_supp ?_
  intro i m _ j n
  exact by_contra fun e => n (r.inside f m e)

theorem Rows.inside_answer (r : Rows M F d P u) (f : Focus M F d P H)
    (h : answer F d P u H s i ≠ 0) : i ∈ H :=
  by_contra fun e => (clip_ne h).2 (r.bounded f s i e)

end
end FastLDMI.Blocking.Regions
