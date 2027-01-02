import NR15.Tier.FoldMotion
/-! A single correction at the globally unique white departure
suffices. All ordinary splits use the final grid directly. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

def Exits (p : Level.Sound n x) (q : Slot x) (i j : Fin n) :=
  i ∈ Core p q ∧ j ∈ Body p q \ Core p q

structure Display (p : Level.Sound n x) (Y : ℕ → Fin n → Fin n → F) (K : Grid F) : Prop where
  blank : ∀ i j : Fin n, ink x i → ink x j → K i.val j.val = 0
  final : ∀ i j : Fin n, ink x i → ¬ink x j → (¬∃ q, Exits p q i j) →
    K i.val j.val = Y (Level.directory x).1 i j
  depart : ∀ (q : Slot x) (i j : Fin n), ink x i → ¬ink x j → Exits p q i j →
    K i.val j.val = action p q (gate p q j) (Y (time q)) i j

theorem separated (p : Level.Sound n x) (e : Level.label x i.val 0 ≠ Level.label x j.val 0)
    (u : i ∈ Body p q) (v : j ∈ Body p q) : False :=
  e ((near_iff p).mpr (Level.earlier p.own p.order (Nat.zero_le _)
    ⟨_,in_body.mp u,in_body.mp v⟩)).2.2

theorem stays (a : Apart x (bot q) i j) (u : i ∈ Core p q) (w : j ∈ Core p q) :
    ¬∃ r, Exits p r i j := by
  rintro ⟨r,v,m⟩
  rcases lt_trichotomy (time q) (time r) with l|l|l
  · exact split_stops a le_rfl (shrink p q u) l (shrink p r v) (mem_sdiff.mp m).1
  · obtain rfl := time_inj l
    exact (mem_sdiff.mp m).2 w
  exact (mem_sdiff.mp m).2 ((overlap (shrink p r v) (shrink p q u) l).2 (shrink p q w))

variable {Y : ℕ → Fin n → Fin n → F} {K : Grid F}
namespace Moves
variable (v : Moves p C Y)
include v

theorem freeze (u : j ∈ Body p q \ Core p q) (e : ink x i) (f : ¬ink x j) :
    Y (Level.directory x).1 i j = Y (time q) i j := by
  apply v.unchanged e f (time_bound q).le le_rfl
  intro r l _ _ m
  rcases l.eq_or_lt with h|h
  · obtain rfl := time_inj h
    exact (mem_sdiff.mp u).2 m
  exact (mem_sdiff.mp u).2 ((overlap (mem_sdiff.mp u).1 (shrink p r m) h).2 (shrink p r m))

theorem reads (h : Physical x C) (g : Sums n x) (t : Display p Y K) :
    Reads x C K := by
  constructor
  · intro i j e a
    by_cases f : ink x j
    · obtain ⟨A,rfl⟩ := h.root
      rw [t.blank _ _ e f,shade,Matrix.of_apply,ite_eq_left e,ite_eq_left f]
    have z : ¬∃ q, Exits p q i j :=
      fun ⟨q,m,w⟩ => separated p a (shrink p q m) (mem_sdiff.mp w).1
    rw [t.final _ _ e f z,← v.init i j e f]
    exact v.unchanged e f (Nat.zero_le _) le_rfl
      (fun r _ _ m w => separated p a (shrink p r m) (shrink p r w))
  intro d i j e a
  by_cases f : ink x j
  · obtain ⟨A,l,_⟩ := h.lower d i j a.1
    rw [t.blank _ _ e f,l,shade,Matrix.of_apply,ite_eq_left e,ite_eq_left f]
  obtain ⟨q,l,b,m,w⟩ := split_slot p h a
  have u := in_limit l b m
  have o := in_limit l b w
  have r := resident_row u e
  have value : action p q (d+1) (Y (time q)) i j = trace x C (d+1) i j :=
    (action_eq _ _ u o e f (v.begin_at h g q)).trans
      (action_trace p h g e f l b m w a.1.1 a.1.2.1)
  rcases b.eq_or_lt with rfl|b
  · have y : j ∈ Core p q := in_core.mpr w
    have last : Y (Level.directory x).1 i j = Y (time q+1) i j :=
      v.unchanged e f (time_bound q) le_rfl (fun s k _ c n =>
        split_stops a le_rfl u k (shrink p s c) (shrink p s n))
    rw [t.final _ _ e f (stays a r y),last,v.step _ _ _ e f,ite_eq_left (And.intro r y)]
    exact value
  obtain ⟨x,l⟩ := exit_depth a l b r w
  rw [t.depart q i j e f ⟨r,l⟩,x]
  exact value

end Moves
end Wave
end NR15.Tier.Fold
