import FastLDMI.Blocking.Blueprint

/-! The support and all forced contacts of each scalar row. -/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}

open Layers

variable {U : Type} [DecidableEq U]
    {l : Ladder (V T I R) U} {p : Places U (V T I R)}
    {G : Records U K} {v : U → Word (V T I R) K} {claim : U → Finset I}
    {Q J : Finset U} {z : Option (V T I R → K)} {c : V T I R} {o : U}

    {m : U → U} {g : U → ℤ} {label : U → V T I R} {B : Stock T I R K}
    {h : ℤ} {k : ℕ} {i' j' y' : U}


namespace Blueprint
variable (r : Blueprint M F d P H u B l m g h label v claim)
include r


theorem place (w : values v i' j ≠ 0) :
    label i' ∈ H ∧ Awake P (label i') ∧ j ∈ pocket P (label i') ∧ F.level d j = g i' := by
  have nz : v i' ≠ none := by
    intro z
    simp [values,z,Word.decode] at w
  have q : i' ∈ l.ordinary := by_contra fun n => nz (r.mute n)
  rcases mem_union.mp q with b|b
  · have k := r.origin.mem b
    obtain ⟨_,a,h⟩ := floor_mem.mp (r.focus.on_dais (s := ∅) k)
    have e : j = label i' := by
      by_contra t
      simp [values,(r.source b).2,basis,t] at w
    rw [e,(r.source b).1]
    exact ⟨h,a,pocket_self ..,r.focus.bottom_level r.bottom k⟩
  rcases mem_union.mp b with t|t
  · obtain ⟨c,k,s,rfl⟩ := r.allX _ t
    obtain ⟨q,n,b⟩ := r.entrance s
    have z : ¬ l.Needs c k := fun e => nz (n e)
    obtain ⟨l',v'⟩ := b z
    have e : j = leftOf c := by
      by_contra t
      simp [values,v',basis,t] at w
    simp only [Ladder.Needs,not_or,not_not] at z
    have a := (r.standalone s.1).mp z.2
    obtain ⟨_,m,h⟩ := floor_mem.mp (r.focus.mate_mem (t := ∅)
      (engaged_mem.mpr ⟨show c ∈ present F P H univ from r.here s.1,a⟩))
    rw [e,l',r.focus.left_level (r.here s.1) a,q,z.1]
    exact ⟨h,m,pocket_self ..,by simp⟩
  obtain ⟨c,k,s,u⟩ := r.exits t
  obtain ⟨g',e,b⟩ := r.exit s u
  obtain ⟨w',m,p,v',_⟩ := b.resolve_left nz
  obtain ⟨h,_,_,a⟩ := blocks_mem.mp (r.here s.1)
  rw [values,v'] at w
  obtain ⟨j',b'⟩ := ((r.available s.1).valid _ m).label r.truth.toRows a (r.right s.1) w
  rw [e,g',b',p]
  exact ⟨h,a,j',by simp⟩

theorem grades (i : U) : Supp (H.filter (fun x => F.level d x = g i)) (Word.decode (v i)) := by
  intro j n
  by_contra m
  obtain ⟨h,_,p,l⟩ := r.place m
  exact n (mem_filter.mpr ⟨r.focus.inside h p,l⟩)

theorem supported (i : U) : Supp (pocket P (label i)) (values v i) :=
  fun _ n => by_contra fun h => n (r.place h).2.2.1

theorem product (i j : U) :
    pull (table F d P H) (values v) i j =
      if label i = label j then 0 else
      if g i + g j = 2*F.atCut d H then contact F.A (values v i) (values v j) else 0 := by
  by_cases e : label i = label j
  · rw [if_pos e]
    exact r.focus.zero_contact (r.supported i) (by rw [e]; exact r.supported j)
  rw [if_neg e]
  by_cases b : ∃ x, values v i x ≠ 0
  · by_cases c : ∃ y, values v j y ≠ 0
    · obtain ⟨_,b⟩ := b
      obtain ⟨_,c⟩ := c
      exact r.focus.product (r.place b).2.1 (r.place c).2.1 e
        (fun _ w => (r.place w).2.2) (fun _ w => (r.place w).2.2)
    push Not at c
    have q : values v j = 0 := funext c
    simp [pull,q,contact_zero_right]
  push Not at b
  have q : values v i = 0 := funext b
  simp [pull,q,contact_zero_left]

theorem dye : l.Dye m v (table F d P H) g (2*F.atCut d H) where
  toPins := r.toPins
  alt := r.focus.alt
  mute := r.mute
  blind := fun _ _ s => (r.entrance s).2.1
  balance := r.balance
  locks := fun _ _ h => r.lock h
  physical := by
    intro i j a
    by_contra e
    apply a
    rw [r.product,if_neg e]
    simp

abbrev recordsOf (r : Blueprint M F d P H u B l m g h label v claim) := r.dye.records

theorem bands : l.Bands r.recordsOf v (base F d) where
  even := ⟨F.atCut d H,rfl⟩
  entranceLevel := fun _ _ s => (r.entrance s).1
  exitLevel := fun _ _ s _ a b => (r.exit s ⟨a,b⟩).1
  direct := by
    intro i m
    obtain ⟨c,k,s,rfl⟩ := r.allX _ m
    obtain ⟨_,a,b⟩ := r.entrance s
    by_cases n : l.Needs c k
    · simp [a n,Word.Simple]
    rw [(b n).2]
    exact Word.single_simple _ _
  cap := by
    intro c k s y a b n
    obtain ⟨p,_,w⟩ := r.exit s ⟨a,b⟩
    rcases w with z|⟨e,h,q,v',_⟩
    · simp [z,Word.Simple] at n
    have a' := (r.available s.1).valid _ h
    have aux : Aux c := by_contra fun m => n (by rw [v']; exact a'.plain m)
    obtain ⟨j,rfl⟩ := aux
    have le := r.focus.delay (r.here s.1) a' r.truth.toRows
    rw [q] at le
    change g y + _ + 2 ≤ 2*F.atCut d H
    rw [p]
    simpa using le

theorem fits [Fintype U] (o : U) : FitPair r.recordsOf o v := r.dye.composed.fits r.bands o

theorem station : Station M F d P H u l ⟨label,leftOf⟩ r.recordsOf v claim where
  focus := r.focus
  reference := r.truth
  wiring := r.dye.composed
  names := r.names
  units := r.units
  align := r.align
  mate := rfl
  standalone := fun _ a => r.standalone a
  matrix := r.dye.agrees
  gaps := r.gaps
  earned := by
    intro c k s y q w
    obtain ⟨_,_,z|⟨e,n,b,l,t⟩⟩ := r.exit s q
    · simp [values,z,Word.decode] at w
    have a := (r.available s.1).valid _ n
    rw [t,values,l]
    exact ⟨a.subset,a.count.trans b,a.direction⟩
  offers := by
    intro d' c m s p q h k a
    obtain ⟨e,w,t,g⟩ := (r.available m).detects d' s p q h
    obtain ⟨y,b,v'⟩ := r.full m _ w
    have le := le_peak w
    have e' : e.1 - 1 = k := by omega
    rw [e'] at b
    rw [r.depth m]
    exact ⟨by omega,_,b,by rw [values,v']; exact g⟩

end Blueprint

end
end FastLDMI.Blocking.Regions
