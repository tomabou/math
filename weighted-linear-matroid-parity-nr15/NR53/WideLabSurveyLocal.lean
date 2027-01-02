import NR53.WideLabUpperLocalPair
import NR53.RestitchHubs
import NR53.RestitchFavor

/-! An inactive complement can be represented by a single auxiliary part. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill
open Matrix Finset Skew Wedge Front Phys
variable {F : Type} [Field F] [DecidableEq F] {n d o m a b : ℕ}
variable {x : File F} {r : Bool} {i j k : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root f g : Fin n → Fin n} {r₀ : Mem ℕ} {h h' : Fin n → Pile F}
  {C : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ Q₀ Q₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {G T R : Fin n → FamilyOut F (Fin n)}
open Reader
open Packing Restitch
open scoped Classical
open Skew.Hubs Wedge.Replay
variable {ν : Fin n → Fin n}

def Partners (L : Set (Fin n)) := ∀ i ∉ L, ∃ j ∉ L, j ≠ i

theorem Partners.shift (z : Partners (L ∪ J)) (u : Disjoint L J)
    (v : ∀ i ∈ J, ∃ j ∈ J, j ≠ i) : Partners L := by
  intro i h
  by_cases y : i ∈ J
  · obtain ⟨j,d,t⟩ := v _ y
    exact ⟨j,Set.disjoint_left.mp u.symm d,t⟩
  obtain ⟨j,d,t⟩ := z _ (fun e => e.elim h y)
  exact ⟨j,fun w => d (.inl w),t⟩

structure Exterior (L : Set (Fin n)) (ν : Fin n → Fin n) : Prop where
  outside : ∀ i ∉ L, ν i ∉ L
  fixed : ∀ i ∉ L, ν (ν i) = ν i
  mate : ∀ i ∉ L, ν i = i → ∃ j ∉ L, ν j = i ∧ j ≠ i

theorem Partners.exterior (z : Partners L) : ∃ ν, Exterior L ν := by
  by_cases h : ∃ i, i ∉ L
  · obtain ⟨i,e⟩ := h
    exact ⟨fun _ => i,fun _ _ => e,fun _ _ => rfl,by
      intro j _ m
      obtain ⟨k,q,r⟩ := z _ e
      exact ⟨k,q,m,r.trans_eq m⟩⟩
  push Not at h
  exact ⟨id,fun _ e => e,fun _ _ => rfl,fun i e => (e (h i)).elim⟩

/-! Extend the exposed children by the inactive exterior for local pivot geometry. -/
namespace Tops
open Restitch.Station
variable (e : Tops x C root π q o α B P₀ f G) (z : Exterior α.zone ν)
local notation "E" => Heads α ν f
local notation "Y" => active α ν f

section
local notation "M" => small n x.rows
local notation "σ" => tones n x.rows
local notation "Y₀" => family α ν f q j v A

include e z

theorem center (k : E) (h : k ∈ Y) : k.val ∈ centers f α.zone :=
  ⟨h,(on h).symm.trans k.property⟩

theorem same_zone (i : Fin n) : group α ν f i ∈ α.zone ↔ i ∈ α.zone := by
  by_cases h : i ∈ α.zone
  · rw [on h]
    exact iff_of_true (e.split.inside _ h).1 h
  rw [off h]
  exact iff_of_false (z.outside _ h) h

theorem fixed (i : Fin n) :
    group α ν f (group α ν f i) = group α ν f i := by
  by_cases h : i ∈ α.zone
  · rw [on ((e.same_zone z i).mpr h),on h]
    exact (e.split.inside i h).2
  rw [off (mt (e.same_zone z i).mp h),off h]
  exact z.fixed _ h

theorem other (k : E) : ∃ i, group α ν f i = k.val ∧ i ≠ k.val := by
  by_cases h : k.val ∈ α.zone
  · have u := e.center z k h
    obtain ⟨i,b,y⟩ := (e.part _ u).shelf.other
    exact ⟨i,(on (e.split.closed u b)).trans b,y⟩
  obtain ⟨i,r,b,y⟩ := z.mate _ h ((off h).symm.trans k.property)
  exact ⟨i,(off r).trans b,y⟩

def hubs (e : Tops x C root π q o α B P₀ f G) (z : Exterior α.zone ν)
    (j : Fin n) (v : Fin n → F) (A : Form F (Fin n → F)) :
    Hubs (family α ν f q j v A) (Heads α ν f) where
  ofAxis i := ⟨group α ν f i,e.fixed z _⟩
  hub := Subtype.val
  tip := Subtype.val
  own i := Subtype.ext i.property
  diff i := Ne.symm i.property
  cover i := by
    by_cases c : group α ν f i = i
    · exact .inl c.symm
    exact .inr ⟨⟨i,c⟩,rfl⟩
  exists_tip i := by
    obtain ⟨k,g,h⟩ := e.other z i
    exact ⟨⟨k,fun a => h (a.symm.trans g)⟩,Subtype.ext g⟩
  direction _ := rfl

end

/-! Reindex the full child responses and preserve their star spans. -/
section
local notation "U" => e.hubs z j v A
local notation "M" => small n x.rows
local notation "σ" => tones n x.rows
local notation "Y₀" => family α ν f q j v A

section

include e z

theorem mem (i : Fin n) : (U).ofAxis i ∈ Y ↔ i ∈ α.zone := e.same_zone z i

theorem area : domain U Y = α.zone := Set.ext fun i => e.mem z i

theorem owned (h : i ∈ α.zone) : (U).hub ((U).ofAxis i) = f i := on h

theorem part_eq (k : Heads α ν f) (h : k ∈ Y) :
    {i | (U).ofAxis i = k} = Reader.part f k.val := by
  ext i
  constructor
  · intro r
    change (U).ofAxis i = k at r
    have b : i ∈ α.zone := (e.mem z (j:=j) (v:=v) (A:=A) i).mp (r.symm ▸ h)
    exact (e.owned z (j:=j) (v:=v) (A:=A) b).symm.trans (congrArg Subtype.val r)
  intro r
  exact Subtype.ext ((on (e.split.closed (e.center z k h) r)).trans r)

include j v A in
theorem labels :
    Spin.Parallel P₀ (Join (fun k : Heads α ν f => G k.val) Y) := by
  have b : Join (fun k : Heads α ν f => G k.val) Y =
      Join G (centers f α.zone) := by
    apply Join.names (f:=Subtype.val) (g:=(U).ofAxis)
    · exact fun k y => ⟨e.center z k y,(U).own k,rfl⟩
    intro i h
    have y : (U).hub ((U).ofAxis i) = i := (e.owned z h.1).trans h.2
    exact ⟨(e.mem z i).mpr h.1,y⟩
  rw [b]
  exact e.raw
theorem stars_ok (k : E) (h : k ∈ Y) :
    Realizes q σ (G k.val) (stars F ((U).hub k) {i | (U).ofAxis i = k}) := by
  rw [e.part_eq z k h]
  exact (e.part k.val (e.center z k h)).shelf.real (odd _ _)

end

/-! The exposed star product fills its whole local hyperplane. -/
section

include e z

theorem clean (h : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (m : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0) :
    (U).NoInside (Y₀).B := by
  intro i k a
  have b : group α ν f i = group α ν f k := congrArg Subtype.val a
  have u : A.val (axis F i) (axis F k) = 0 := by
    by_cases r : i ∈ α.zone
    · have t : k ∈ α.zone := (e.same_zone z k).mp (b ▸ (e.same_zone z i).mpr r)
      rw [on r,on t] at b
      exact m _ _ ((e.split.same i r k t).mp b)
    rw [h _ r,LinearMap.zero_apply]
  change tightMatrix q A i k = 0
  simp [tightMatrix,u]

theorem localized (pos : 0 < l) (held : j ∈ α.zone) (h : v j = 1)
    (allow : Allowed q σ j v) (legal : Wedge.Legal q σ A)
    (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (sm : ∀ i ∉ α.zone, v i = 0)
    (real : Realizes (stretch q j l) σ (Spin.installed P₀ q A j v) (stars F j α.zone)) :
    Localized U Y j := by
  have m : ∀ i, (U).ofAxis i ∈ Y ↔ i ∈ α.zone := e.mem z
  refine ⟨(m j).mpr held,?_,?_,?_,?_⟩
  · change Spin.atPrice q j v j = _
    simp [Spin.atPrice,h]
  · intro i t
    change Spin.atPrice q j v i = _
    simp [Spin.atPrice,sm i (mt (m i).mpr t)]
  · intro i t k
    change tightMatrix q A i k = _
    simp [tightMatrix,off i (mt (m i).mpr t)]
  refine recover_span (R:=U) (S:=Y) (P:=fun k => G k.val) (e.stars_ok z)
    (odd _ _) legal allow rfl rfl (e.labels z (j:=j) (v:=v) (A:=A)) pos ?_
  rw [e.area z]
  exact real

end

end

end Tops

end NR53.Branched.Refill
