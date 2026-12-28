import GMP.Local
import GMP.Refresh.Probe

/-!
# Testing an arbitrary correction against the occupied minor

All equations use the one realized support. The solution is
extended by zero to the full index type.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

open Face.Stair

variable {J K : h.Peak} {p : h.Loose} {g : h.Group}
  {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug}
  {A L X Y : SignalSpace n m} {d : ℕ}

namespace Bag

variable {h} (B : h.Bag)

structure Reply (L C : SignalSpace n m) : Prop where
  here : B.Here C
  image : ∀ x ∈ B.W, face t C x = L x

theorem has_reply (L : SignalSpace n m) : ∃ C, B.Reply L C :=
  ⟨Pf.response t B.W L,fun _ nz => Pf.response_here nz,
    fun _ m => Pf.response_image (history_core _ h.ok).bi B.regular_W _ m⟩

theorem actual_reply (sol : B.Solves c₁ C) : B.Reply (B.load c₁) C :=
  ⟨sol.here,sol.solves⟩

theorem lit : h.Illuminated B.proposal := h.light B.counts B.regular_W

theorem reply_pair (r : B.Reply L C) (s : B.Here E) : E ⬝ᵥ L = ∑ x, E x * face t C x := by
  apply sum_congr rfl
  intro x _
  by_cases nz : E x = 0
  · rw [nz,zero_mul,zero_mul]
  rw [r.image _ (s _ nz)]

theorem reciprocal (r : B.Reply L C) (s : B.Reply A E) : A ⬝ᵥ C = L ⬝ᵥ E := by
  rw [dotProduct_comm A,dotProduct_comm L,B.reply_pair s r.here,B.reply_pair r s.here,
    Harmonic.symmetric]

theorem reply_limit (r : B.Reply L C) (lower : ∀ u, L u ≠ 0 → f ≤ h.level u)
    (nz : C x ≠ 0) : h.level x + f ≤ 2*k+1 := by
  obtain ⟨y,my,on,cover⟩ := Pf.remainder (history_core _ h.ok).bi B.regular_W r.here nz
  have a := B.deleted_pair (r.here _ nz) my cover
  rw [r.image y (mem_of_mem_erase my)] at on
  exact (Nat.add_le_add_left (lower y on) _).trans a

theorem local_surface (here : B.Here C) (J : h.Peak) :
    h.InsideSignal J.val B.proposal (h.limitTo J.val C) := by
  intro x nz
  obtain ⟨mx,on⟩ := h.limit_support nz
  rw [B.zone_W]
  exact mem_inter.mpr ⟨mx,here _ on⟩

end Bag
end GMP.Panels.FrozenChart
