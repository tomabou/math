import FastLDMI.Blocking.Packets

/-!
Conversion of one local sweep to a packet. Replay is required only
for paths actually retained by the sweep. Their lengths and the
lengths of the lists they produce are both bounded here.
-/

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

variable {U : Type} [DecidableEq U] [Fintype U]
    {l : Ladder (V T I R) U} {p : Places U (V T I R)}
    {G : Records U K} {v : U → Word (V T I R) K} {claim : U → Finset I}
    {Q J : Finset U} {z : Option (V T I R → K)} {c : V T I R} {o : U}


abbrev Inventory {U T I R K : Type} (L : List (Shelf U (V T I R) K)) :=
  L.flatMap Prod.snd

def certify (decode : Track U → List I) (e : Entry U (V T I R) K) :
    Voucher T I R K := (decode e.2 |>.length,e.1,decode e.2)

structure Capsule (M : Mat (Axes T I) K) (F : Frozen T I R K) (d : ℕ)
    (P : Finset (Finset (V T I R))) (H : Finset (V T I R)) (u : Family T I R K)
    (l : Ladder (V T I R) U) (p : Places U (V T I R)) (G : Records U K)
    (v : U → Word (V T I R) K) (claim : U → Finset I)
    (a : R) (o : U) (h : ℕ) : Prop extends Station M F d P H u l p G v claim where
  cut : ExistsCut F H
  split : splits H a
  start : Target l p H {o} ∅
  plane : Plane G o h
  price : G.g o = F.level d (tip a)
  time : (h:ℤ) = F.atCut d H
  grades : ∀ i, Supp (H.filter (fun x => F.level d x = G.g i)) (Word.decode (v i))

def height (G : Records U K) (o : U) (h : ℕ) := 2*((h:ℤ)-G.g o).toNat

variable {h : ℕ} {L : List (Shelf U (V T I R) K)} {e : Entry U (V T I R) K}

omit [Field K] [Fintype T] [Fintype I] [Fintype R] [Fintype U]
    [DecidableEq T] [DecidableEq I] [DecidableEq R] [DecidableEq U] in
theorem Inventory.length (L : List (Shelf U (V T I R) K)) :
    (Inventory L).length = supply L := by
  simp [Inventory,supply,Forest.tally,List.length_flatMap]

structure Replay (l : Ladder (V T I R) U) (G : Records U K) (claim : U → Finset I)
    (L : List (Shelf U (V T I R) K)) (decode : Track U → List I) : Prop where
  nodup : ∀ e ∈ Inventory L, (decode e.2).Nodup
  agrees : ∀ e ∈ Inventory L, (decode e.2).toFinset = harvest l claim (records G.m e.2)

namespace Capsule
variable (r : Capsule M F d P H u l p G v claim a o h)
    (rack : Rack G o v (G.g o) (height G o h) L)
include r

omit [Fintype U] in
theorem top : (height G o h : ℤ) = 2*F.atCut d H - 2*G.g o := by
  have := r.time
  have := r.plane.low
  unfold height
  omega

omit [Fintype U] in
theorem budget : height G o h ≤ 2*d := by
  have := r.top
  have := r.cut.depth r.focus.valid
  have := r.plane.nonneg
  omega

include rack

theorem items : (Inventory L).length ≤ H.card := by
  rw [Inventory.length]
  exact rack.bound H (F.level d) r.grades

theorem entry (m : e ∈ Inventory L) :
    let Q := records G.m e.2
    let s := harvest l claim Q
    Earned P u l v claim Q ∧ s ⊆ realSet H ∧ 0 < s.card ∧
      e.2.1.length + e.2.2.length = 2*s.card ∧ s.card ≤ d ∧
      Ray (Word.vector e) (answer F d P u H s) ∧ (∃ i, Word.vector e i ≠ 0) := by
  obtain ⟨b,t,k⟩ := List.mem_flatMap.mp m
  obtain ⟨u,lo,hi⟩ := rack.valid t
  obtain ⟨q,n,w,z⟩ := r.exactOutput r.start u k
  have eq := (u.realized _ k).length
  have le := r.budget
  exact ⟨q,n,by omega,by omega,by omega,z,u.used _ k⟩

theorem detects (m : 0 < (s ∩ realSet H).card) {z : V T I R → K}
    (b : test z (answer F d P u H s) ≠ 0) :
    ∃ e ∈ Inventory L, (harvest l claim (records G.m e.2)).card = (s ∩ realSet H).card ∧
      test z (Word.vector e) ≠ 0 := by
  let k := (s ∩ realSet H).card
  let y := G.g o + 2*k
  obtain ⟨i,_,w⟩ := exists_ne_zero_of_sum_ne_zero b
  have q := (mul_ne_zero_iff.mp w).2
  obtain ⟨c,t,g⟩ := r.cut
  have p := r.split
  rw [← g] at p
  have f := r.reference.inside_answer r.focus q
  rw [← g] at f
  have a := (r.focus.valid.span _ t _ p).2.2 i f
  rw [g,r.reference.output_level r.focus r.cut r.split q,← r.price] at a
  have eq := r.top
  have lo : G.g o < y := by unfold y k; omega
  have hi : y ≤ G.g o + height G o h := by unfold y k; omega
  obtain ⟨S,n⟩ := rack.find lo hi
  have u : Output G o v y S := (rack.valid n).1
  have dp : 0 < d := by have := r.cut.depth r.focus.valid; omega
  obtain ⟨e,j,x⟩ := r.selected r.start r.plane dp u rfl b
  have m := (r.exactOutput r.start u j).2.2.1
  refine ⟨e,List.mem_flatMap.mpr ⟨_,n,j⟩,?_,x⟩
  unfold y k at m; omega

theorem packet {decode : Track U → List I} (p : Replay l G claim L decode) :
    Offers d (insert H P) (renew F d P u H a) (tip a)
      ((Inventory L).map (certify decode)) := by
  constructor
  · rw [List.length_map,r.focus.merged r.split.1]
    exact r.items rack
  · intro y m
    obtain ⟨e,t,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,n,b,_,_,q,w⟩ := r.entry rack t
    have h := p.nodup e t
    have e' := p.agrees e t
    simp only [certify]
    refine ⟨?_,h,rfl,?_,?_,w,fun j => (j ⟨a,rfl⟩).elim⟩
    · rw [← List.toFinset_card_of_nodup h,e']
      exact b
    · rw [e',r.focus.crew_merged r.split]
      exact n
    rw [e',renew,Function.update_self]
    exact q
  intro _ s k z b
  rw [weight,r.focus.crew_merged r.split] at k ⊢
  rw [renew,Function.update_self] at b
  obtain ⟨e,t,q,w⟩ := r.detects rack k b
  refine ⟨_,List.mem_map_of_mem t,?_,w⟩
  simp only [certify,← List.toFinset_card_of_nodup (p.nodup _ t),p.agrees _ t,q]

end Capsule

end
end FastLDMI.Blocking.Regions
