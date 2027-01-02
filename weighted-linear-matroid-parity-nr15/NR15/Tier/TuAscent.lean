import NR15.Tier.TtAscent

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical Branched.Rescan.Period
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h h' : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}

open Phys.Bands Branched.Rescan
variable {δ δ' f₀ f₁ : Fin n → ℕ} {x₀ x₁ : Pencil F} {S : Outline F n}

variable {r : Layer F n} {e : Segment} {τ : Account n} {k₀ : ℕ}
open NR15.Watch
open Pencil

variable {y₀ : Atlas F} {ξ ξ' : ℕ → Fin n → F} {book book' : Mem Segment}

def distance (h h' : Fin n → Pile F) (i : Fin n) :=
  Repair.length (h i) - Repair.length (h' i)

structure Via (S : Outline F n) (color : Fin n → Bool)
    (T R : ℕ) (book : Mem Segment) (ξ : ℕ → Fin n → F)
    (g : Fin n → Fin n) (p : Fin n → ℤ) (h : Fin n → Pile F)
    (K : Matrix (Fin n) (Fin n) F) : Prop where
  below : ∀ i, Repair.length (h i) ≤ Repair.length (S.pile i)
  advance : ∀ (U₀ : Invoice F n), color = U₀.color →
    ∀ (D : Matrix (Fin n) (Fin n) F) (y : Atlas F),
      Restored U₀ g p h K D y → Rows ξ R D y.1 →
      ∃ D₀, Restored U₀ S.pin S.price S.pile S.table D₀ (retrace T book R y) ∧
        Ascent n R y.1 (retrace T book R y).1 (distance S.pile h)

theorem Via.bridge (l : Via S color T R book ξ g p h K) :
    Bridge S color T R book ξ g p h K := by
  intro U b D y z a
  obtain ⟨G,w,_⟩ := l.advance U b D y z a
  exact ⟨G,w⟩

theorem Via.start (color : Fin n → Bool) (T : ℕ)
    (book : Mem Segment) (ξ : ℕ → Fin n → F) (S : Outline F n) :
    Via S color T 0 book ξ S.pin S.price S.pile S.table := by
  refine ⟨fun _ => le_rfl,fun _ _ _ y c _ => ⟨_,c,?_⟩⟩
  rw [show distance S.pile S.pile = fun _ => 0 by ext; simp [distance]]
  exact Ascent.start n y.1

set_option maxHeartbeats 1500000 in
theorem Via.step (l : Via S r.side T R book ξ r.top r.old h K)
    (q : SoundAt r.top r.price r.child (transport r.change K))
    (d₀ : Division r h h')
    (m : ∀ i, r.hours i ≤ span T R) (t : AtRoot r (book' R))
    (u : ∀ k < R, book' k = book k) (c : ShiftRows r ξ ξ' R) :
    Via S r.side T (R+1) book' ξ' r.child r.price h' (transport r.change K) := by
  refine ⟨fun i => ?_,?_⟩
  · have o := d₀.length i
    have w := l.below i
    omega
  intro U₀ b D y z a
  obtain ⟨G,w,f⟩ := z.parent q d₀ b m t a c
  rw [retrace_step T u rfl]
  obtain ⟨D₀,H,A⟩ := l.advance U₀ b G _ w f
  refine ⟨D₀,H,?_⟩
  obtain ⟨M,V,_⟩ := z.table
  have j := V.promote (enter_root z b t) m q z.localD z.prices (color_root z b) (a.signal c)
  have L := j.ascent.chain A
  rw [Nat.add_comm 1, show (fun i => r.hours i + distance S.pile h i) = distance S.pile h' by
    funext i
    have o := d₀.length i
    have w := l.below i
    unfold distance
    omega] at L
  exact L

theorem advance_more (u : LoadedAt x₀ g color p h f₀) (v : Roots root g color p h K M)
    (q : Via S color T R x₀.saved (vectors n x₀) g p h K) (a : Cursor z T g h f₀ δ) :
    let f := allowance T R f₀
    let y := used x₀ (span T R) (phase R) R
    let r := nextLayer v (phase R) f
    Via S color T (R+1) y.saved (vectors n y) r.child r.price
      (dropPile (scheduled h color (phase R) f) h g) (transport r.change K) := by
  let f := allowance T R f₀
  have c := loaded_capped u T R
  have w := divide v (scheduled_select h g color (phase R) f)
  exact q.step (r:=nextLayer v (phase R) f) (w.siblings v) w
    (fun i => (bounded a v R i).trans (min_le_right _ _)) (c.save v _ _)
    (fun _ e => Pencil.saved_prefix _ _ e)
    ⟨c.last v _ R,fun _ e => c.previous v _ e⟩

end NR53.Repair.Actual.Middle.Veil

