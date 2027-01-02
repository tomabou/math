import NR53.Relay

/-! P.6 with one selector row for each side of a shared group.
A selected group frees both of its rows. The ordinary column pair
of a shared axis uses one such row. A row axis is connected to
its ordinary column by one further private unit entry. -/
set_option autoImplicit false
namespace NR53.Skew
open Matrix
variable {F I A H V : Type} [Field F]

section

structure Fan (I A H : Type) where
  pos : A → I
  inj : Function.Injective pos
  side : A → H × Bool
  row : A → Bool

namespace Fan
abbrev Key (A H : Type) := (H × Bool) ⊕ A
abbrev PairId (A H : Type) := A ⊕ H ⊕ A
abbrev Slot (I A H : Type) := I ⊕ PairId A H × Bool

variable (d : Fan I A H)

def tag : Slot I A H → Terminal I (Key A H)
  | .inl i => .inl i
  | .inr (.inl a,false) => .inl (d.pos a)
  | .inr (.inl a,true) => .inr (.inr a,false)
  | .inr (.inr (.inl h),b) => .inr (.inl (h,b),false)
  | .inr (.inr (.inr a),false) =>
    if d.row a then .inr (.inr a,true) else .inl (d.pos a)
  | .inr (.inr (.inr a),true) => .inr (.inl (d.side a),true)

def take (X : Set I) (Y : Set A) (Z : Set H) (C : Set A) : Set (Slot I A H) :=
  {i | match i with
  | .inl j => j ∈ X
  | .inr (.inl a,_) => a ∈ Y
  | .inr (.inr (.inl h),_) => h ∈ Z
  | .inr (.inr (.inr a),_) => a ∈ C}

variable {d} {X : Set I} {Y C : Set A} {Z : Set H}

structure Aligned (d : Fan I A H) (Y : Set A) (Z : Set H) (C : Set A) : Prop where
  separate : Set.InjOn d.side C
  gates : ∀ h b, h ∈ Z ↔ (h,b) ∈ d.side '' C
  switches : ∀ a, a ∈ Y ↔ d.row a = true ∧ a ∈ C

theorem tag_inj (x : ∀ a, d.pos a ∉ X) (row : ∀ a ∈ Y, d.row a = true) :
    Set.InjOn d.tag (take X Y Z C) ↔ Set.InjOn d.side C := by
  constructor
  · intro q a ha b hb e
    have t := @q (.inr (.inr (.inr a),true)) ha (.inr (.inr (.inr b),true)) hb
      (by simp [tag,e])
    simpa using t
  · intro h
    have y := d.inj
    unfold Set.InjOn at h ⊢
    rintro (i|⟨a|b|a,z⟩) hi (j|⟨l|k|l,u⟩) hj e <;>
      simp only [take,Set.mem_ofPred_eq] at hi hj <;>
      try cases z
    all_goals try cases u
    all_goals simp only [tag] at e
    all_goals grind [Function.Injective]

theorem gates (h : H) (b : Bool) :
    Sum.inr (.inl (h,b),false) ∈ d.tag '' take X Y Z C ↔ h ∈ Z := by
  refine ⟨?_,fun s => ⟨.inr (.inr (.inl h),b),s,rfl⟩⟩
  rintro ⟨(i|⟨a|k|a,z⟩),e,t⟩ <;> try cases z
  all_goals simp only [tag] at t
  all_goals simp only [take,Set.mem_ofPred_eq] at e
  all_goals grind

theorem plugs (h : H) (b : Bool) :
    Sum.inr (.inl (h,b),true) ∈ d.tag '' take X Y Z C ↔ (h,b) ∈ d.side '' C := by
  constructor
  · rintro ⟨(i|⟨a|k|a,z⟩),e,t⟩ <;> try cases z
    all_goals simp only [tag] at t
    all_goals first | exact ⟨a,e,Sum.inl.inj (Prod.mk.inj (Sum.inr.inj t)).1⟩ | grind
  · rintro ⟨a,v,m⟩
    exact ⟨.inr (.inr (.inr a),true),v,by simp [tag,m]⟩

theorem levers (a : A) :
    Sum.inr (.inr a,false) ∈ d.tag '' take X Y Z C ↔ a ∈ Y := by
  refine ⟨?_,fun s => ⟨.inr (.inl a,true),s,rfl⟩⟩
  rintro ⟨(i|⟨l|k|l,z⟩),e,t⟩ <;> try cases z
  all_goals simp only [tag] at t
  all_goals simp only [take,Set.mem_ofPred_eq] at e
  all_goals grind

theorem holes (a : A) :
    Sum.inr (.inr a,true) ∈ d.tag '' take X Y Z C ↔ d.row a = true ∧ a ∈ C := by
  refine ⟨?_,fun ⟨s,t⟩ => ⟨.inr (.inr (.inr a),false),t,by simp [tag,s]⟩⟩
  rintro ⟨(i|⟨l|k|l,z⟩),e,t⟩ <;> try cases z
  all_goals simp only [tag] at t
  all_goals simp only [take,Set.mem_ofPred_eq] at e
  all_goals grind

end Fan

end

/-! Exact correspondence, with auxiliary labels erased. The
unchanged part X can include ordinary pairs and arbitrary units. -/
namespace Fan
variable {d : Fan I A H} {X : Set I} {Y C : Set A} {Z : Set H}

theorem aligned_iff (x : ∀ a, d.pos a ∉ X) (row : ∀ a ∈ Y, d.row a = true) :
    d.Aligned Y Z C ↔ Set.InjOn d.tag (take X Y Z C) ∧
      Matched (d.tag '' take X Y Z C) := by
  rw [tag_inj x row]
  constructor
  · intro w
    refine ⟨w.separate,?_⟩
    rintro (⟨h,b⟩|a) s <;> cases s <;>
      simp only [Bool.not_true,Bool.not_false,gates,plugs,holes,levers,w.switches]
    · exact (w.gates h b).mp
    · exact (w.gates h b).mpr
    · exact id
    · exact id
  · rintro ⟨e,b⟩
    refine ⟨e,fun h l => ?_,fun a => ?_⟩
    · rw [← gates (C := C) (Y := Y) (d := d) (X := X),← plugs (Y := Y) (Z := Z) (X := X)]
      exact ⟨b _ false,b _ true⟩
    · rw [← levers (C := C) (Z := Z) (d := d) (X := X),← holes (Y := Y) (Z := Z) (X := X)]
      exact ⟨b _ false,b _ true⟩

theorem Aligned.image (e : d.Aligned Y Z C) (X : Set I) :
    visible (d.tag '' take X Y Z C) = X ∪ d.pos '' C := by
  ext i
  change Sum.inl i ∈ d.tag '' _ ↔ _
  constructor
  · rintro ⟨(j|⟨a|h|a,b⟩),p,q⟩ <;> try cases b
    all_goals simp only [tag] at q
    all_goals simp only [take,Set.mem_ofPred_eq] at p
    all_goals first
      | exact Or.inl ((Sum.inl.inj q) ▸ p)
      | exact Or.inr ⟨a,((e.switches a).mp p).2,Sum.inl.inj q⟩
      | exact Or.inr ⟨a,p,by grind⟩
      | grind
  · rintro (s|⟨a,q,rfl⟩)
    · exact ⟨.inl i,s,rfl⟩
    by_cases u : d.row a
    · exact ⟨.inr (.inl a,false),(e.switches _).mpr ⟨u,q⟩,rfl⟩
    · exact ⟨.inr (.inr (.inr a),false),q,by simp [tag,u]⟩

theorem aligned_exists :
    (∃ Y Z, d.Aligned Y Z C) ↔ Set.InjOn d.side C ∧
      ∀ h, (h,false) ∈ d.side '' C ↔ (h,true) ∈ d.side '' C := by
  constructor
  · rintro ⟨Y,Z,b⟩
    exact ⟨b.separate,fun h => (b.gates h false).symm.trans (b.gates h true)⟩
  · rintro ⟨n,x⟩
    exact ⟨{a | d.row a ∧ a ∈ C},{h | (h,false) ∈ d.side '' C},
      n,fun h b => by cases b; exact Iff.rfl; exact x h,fun _ => Iff.rfl⟩

theorem regular [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype H] [DecidableEq H] [Fintype V] (B : Matrix I I F)
    (x : ∀ a, d.pos a ∉ X) (row : ∀ a ∈ Y, d.row a = true)
    {f : V → Slot I A H} (i : Function.Injective f) (v : Set.range f = take X Y Z C) :
    Regular ((relay (Key A H) B).submatrix (d.tag ∘ f) (d.tag ∘ f)) ↔
      d.Aligned Y Z C ∧ NonsingularOn B (X ∪ d.pos '' C) := by
  rw [range_regular,relay_iff,Set.range_comp,v,← and_assoc]
  have j : Function.Injective (d.tag ∘ f) ↔ Set.InjOn d.tag (take X Y Z C) := by
    rw [← v]
    constructor
    · rintro h _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ e
      exact congrArg f (h e)
    · exact fun h _ _ e => i (h (Set.mem_range_self _) (Set.mem_range_self _) e)
  rw [j,← aligned_iff x row]
  exact and_congr_right fun b => by rw [b.image]

end Fan

end NR53.Skew
