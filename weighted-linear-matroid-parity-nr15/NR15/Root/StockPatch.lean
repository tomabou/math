import NR15.Root.StockMirror

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port

theorem later_plug (p : Later rank a x) :
    ∃ b i, x = plug I b i ∧ rank i (a i) < rank i (b i) := by
  rcases x with x|⟨i,t⟩
  · cases p
  exact ⟨Function.update a i t,i,by simp [plug],by simpa using (show rank i (a i) < rank i t from p)⟩

theorem later_socket (p : rank i (a i) < rank i (b i)) :
    Socket (remaining M o a U) (plug I b i) (tip I b i) :=
  Hollow.free_socket (socket _ _ _) (by simp [used,show b i ≠ a i from
    fun h => p.ne (congrArg _ h.symm)])

variable (w : Setup M W o rank γ id v)
include w

theorem Setup.later_off (p : Later rank a x) :
    slot v id x ∉ (world rank o a (W \ U)).image (slot v id) := by
  intro t
  obtain ⟨y,h,e⟩ := mem_image.mp t
  have q := w.stock a U
  have d := w.inj (q (world_sub h)) (q (in_stock.mpr (.inr p))) e
  subst y
  obtain ⟨b,i,rfl,m⟩ := later_plug p
  have e : o i ≠ a i ∧ b i = a i := in_world.mp h
  exact m.ne (congrArg _ e.2.symm)

theorem Setup.patch_visible
    (u : Visible (Vault.nil A) (slot v id) (remaining M o a U) (world rank o a (W \ U)))
    (z : Clear A ((world rank o a (W \ U)).image (slot v id))) :
    Visible (Vault.nil (Vault.patch (total v) A)) (slot v id)
      (remaining M o a U) (Board.stock rank o a (W \ U)) := by
  intro x hx y hy
  have p := w.stock a U hx
  have q := w.stock a U hy
  rw [nil_access,patch_at (w.scope x p)]
  rcases in_stock.mp hx with r|r
  · rcases in_stock.mp hy with d|d
    · rw [ite_eq_right (w.no_mirror (in_world.mpr r) (in_world.mpr d)),← nil_access A]
      exact u _ (in_world.mpr r) _ (in_world.mpr d)
    rw [z _ _ (.inr (w.later_off d))]
    obtain ⟨c,i,rfl,m⟩ := later_plug d
    have eq := (w.mirror_iff p q).trans (w.mirror_plug q p)
    rw [(later_socket m).col]
    by_cases e : x = tip I c i
    · rw [ite_eq_left (eq.mpr e),ite_eq_left e]
      subst x
      have t : slot v id (tip I c i) < total v := w.foot p
      rw [ite_eq_left t]
    rw [ite_eq_right (mt eq.mp e),ite_eq_right e]
  rw [z _ _ (.inl (w.later_off r))]
  obtain ⟨c,i,rfl,m⟩ := later_plug r
  have eq := w.mirror_plug p q
  rw [(later_socket m).row]
  have n : ¬slot v id (plug I c i) < total v := by rw [slot_plug]; omega
  rw [ite_eq_right n]
  by_cases e : y = tip I c i
  · rw [ite_eq_left (eq.mpr e),ite_eq_left e]
  rw [ite_eq_right (mt eq.mp e),ite_eq_right e]

end NR15.Root.Board
