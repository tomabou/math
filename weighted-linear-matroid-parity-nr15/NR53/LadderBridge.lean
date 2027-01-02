import NR53.OpenMix

/-! Partial permissions on a shared pivot. Keep the empty choice and restrict individual incident pairs even inside one part. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew Skew.Hubs Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {i j : I} {k : H}
  {V G : Type} {C : Family F I V} {S : Hubs C G}
  {x y : Ext F (I → F)} {z b c : I → F}
namespace Ladder
variable {T : Finset U} {L L' : Set H}

def choices (R : Hubs D H) (T : Finset U) (h : H) : Set (Ext F (I → F)) :=
  {x | x = 1 ∨ ∃ i ∈ T, R.tag i = h ∧ x = bothEnds R i}

theorem forget (a : Mix (choices R T) L x) : Mix (virtuals R) L x := by
  induction a with
  | empty => exact .empty _
  | take u q _ h =>
    refine .take u ?_ h
    rcases q with e|⟨i,_,s,t⟩
    · exact .inl e
    · exact .inr ⟨i,s,t⟩

theorem allowed_bundle (a : Mix (choices R T) L x) :
    ∃ l : List U, l.Nodup ∧ (∀ i ∈ l, i ∈ T ∧ R.tag i ∈ L) ∧ x = bundle R l := by
  induction a with
  | empty => exact ⟨[],List.nodup_nil,by simp,rfl⟩
  | @take L h x y v e m ih =>
    obtain ⟨l,n,g,rfl⟩ := ih
    rcases e with rfl|⟨i,p,rfl,rfl⟩
    · rw [one_mul]; exact ⟨l,n,fun i q => ⟨(g i q).1,(g i q).2.1⟩,rfl⟩
    refine ⟨i::l,List.nodup_cons.mpr ⟨fun q => (g i q).2.2 rfl,n⟩,?_,rfl⟩
    intro j q
    rcases List.mem_cons.mp q with rfl|w
    · exact ⟨p,v⟩
    · exact ⟨(g j w).1,(g j w).2.1⟩

theorem allowed_read [Fintype U] (a : Mix (choices R T) L x) :
    readout R c x ∈ R.W T c := by
  obtain ⟨l,n,g,rfl⟩ := allowed_bundle a
  intro z m
  by_contra d
  exact m l.toFinset (fun i h => (g i (List.mem_toFinset.mp h)).1)
    ((bundle_test R c z n (fun _ => List.mem_toFinset.symm)).mp d)

theorem weaken {A : H → Set (Ext F (I → F))} (h : L ⊆ L') :
    blends F A L ≤ blends F A L' := by
  apply Submodule.span_mono
  exact fun _ a => Mix.into a h

/-! Reassemble on the selected pairs after opening. The projection identity for the leading grading holds for the entire permissible product space. -/
section
variable (q : Opening R S) {f : H → G} {M : Set G} {p : I → ℤ} {u : ℤ}

def pieces (q : Opening R S) (f : H → G) (T : Finset U) (k : G) : Set (Ext F (I → F)) :=
  q.send '' {x | Mix (choices R T) {h | f h = k} x}

theorem back (par : ∀ i, f (R.ofAxis i) = S.ofAxis i)
    (h : Mix (pieces (R := R) (S := S) q f T) M x) :
    ∃ z, Mix (choices R T) (f ⁻¹' M) z ∧ q.send z = x := by
  induction h with
  | empty => exact ⟨_,.empty _,q.separates.one⟩
  | @take L k x y u v _ ih =>
    obtain ⟨w,m,rfl⟩ := v
    obtain ⟨z,t,rfl⟩ := ih
    change Mix (choices R T) {h | f h = k} w at m
    refine ⟨_,m.glue t (fun i e => show f i ∈ L from (show f i = k from e).symm ▸ u) (fun _ e => e.1)
      (Set.disjoint_left.mpr fun _ h b => b.2 h),q.separates.mul (h := k) ?_ ?_⟩
    · exact (forget m).owned (fun i e => (par i).symm.trans e)
    · exact (forget t).owned (fun i e h => e.2 ((par i).trans h))

def ideal (q : Opening R S) (f : H → G) (T : Finset U) (p : I → ℤ) (k : G) :=
  leadingSet p (pieces (R:=R) q f T k)

theorem effective [Fintype U] (par : ∀ i, f (R.ofAxis i) = S.ofAxis i)
    (e : q.adj C.c = D.c) (b : Balanced S p u)
    (m : x ∈ blends F (ideal (R:=R) q f T p) M)
    (a : ∀ i, z i ≠ 0 → p i = u)
    (v : z ⬝ᵥ readout (leadHubs S p u) (leading C p u).c x ≠ 0) :
    ∃ w ∈ R.W T D.c, z ⬝ᵥ q.lift w ≠ 0 := by
  let φ := (dotProductEquiv F I z).comp (readout (leadHubs S p u) (leading C p u).c)
  obtain ⟨y,r,w⟩ := realizes (L:=φ) m v
  obtain ⟨y',t,r⟩ := Mix.lift_leading r
  obtain ⟨g,d,rfl⟩ := back q par t
  refine ⟨_,allowed_read d,?_⟩
  rw [← Opening.response q e ((forget d).owned (fun _ _ => Set.mem_univ _)),
    ← b.same_read a r]
  exact w

end

end Ladder

end NR53.Wedge
