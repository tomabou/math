import NR15.Root.MdTickets
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Rank
open NR53 Wedge Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Ledger
open Wedge.Spin.Deferred.Ledger.Masks Palette NR53.Phys NR53.Repair.Actual
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o q i : ℕ} {p r : Mem Bool} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}
variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}
variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {z₂ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns
variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}
variable {g₁ g₂ : V} {h₁ : ℕ}
open NR53.Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}
variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}
variable {v₀ v₁ : Extension F}
variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}
open Circuit
variable {l₀ l₁ : List V} {Z₀ : List (Fin m)}
  {H H₀ : Form F (Fin m → F)} {G : Form F (Fin (Ledger.span n) → F)}
  {U₁ : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f₀ : Module.Dual F (Fin m → F)}
variable {w₁ d₁ t₁ : ℤ}
open Branched
variable {d₀ : Desk F} {a₁ : Agenda.Plan} {σ : Fin m → Bool}
  {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Recover.Tagged F (Fin n) (Fin p₁)}
  {Γ : V → Spin.Structure (Fin m)} {δ₀ : V → Act F m}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}


open Phys Reader

variable {b₂ : Folio F} {n₀ : Notice F} {M₀ : ℕ}
  {m₀ N₂ H₂ b₀ q₀ : ℕ} {lit : Mem Bool}

open NR53.Front Phys.Reader.Collect.Balance Postorder.Split.Pages.Compressed
variable {Δ : Set (Fin n)} {x₀ : Upper (Fin n)} {ρ : Fin n → Fin n} {π₁ : Fin n → ℤ}
  {M₁ N₁ : Mem (Pile F)} {r₁ : Mem Bool} {d₁₀ d₂ : Postorder.Split.Table} {md me : Mem ℕ}
  {δ₂ : ℝ}
local notation "emb" => Function.Embedding.refl (Fin n)


variable [NeZero n]
structure Together (n N H b M : ℕ) [NeZero n] (b₂ : Folio F) (M₁ N₁ : Mem (Pile F)) : Prop where
  upper : Watched n b₂.upper b₂.lit (0,fun _ => 0) b₂.watch N H b M
  lower : Watched n b₂.tape b₂.cold b₂.orders.plan.ends b₂.requests N H b M
  topSize : #(Bands.rowSet n b₂.lit) ≤ H*H
  lowSize : #(Bands.rowSet n b₂.cold) ≤ H*H
  high : Pack.Checked n b₂.upper
  low : Pack.Checked n b₂.tape
  formerly : Uses n b₂.upper M₁
  earlier : Uses n b₂.tape N₁
  up : Bounded M₁ n N
  down : Bounded N₁ n N
  above : b₂.upper.1 ≤ N
  below : b₂.tape.1 ≤ N
  space : 2*(n+H*H) ≤ N
  count : 1 ≤ H
  shelf : b ≤ H
  hit : 2*b₂.cut.1+b₂.active.1 ≤ 16*(H*H)
  route : Fusion b₂.raw n b₂.lit b₂.cold

theorem together (v : Draft b₂.raw b₂.orders b₂.lit b₂.cold emb B B.axis γ base
      b₂.upper b₂.tape Δ x₀ D ρ π₁)
    (z : b₂.width = n)
    (w : Slice.Layout n N₂ H₂ b₀ M₀ b₂.upper d₁₀ md b₂.lit)
    (s : Slice.Layout n N₂ H₂ b₀ M₀ b₂.tape d₂ me b₂.cold)
    (f : Bands.Compact n b₂.lit b₂.upper) (g : Bands.Compact n b₂.cold b₂.tape)
    (dark : ∀ g, ∃ i ∈ B.area g, b₂.lit i.val = true)
    (d : ∀ i : Fin n, b₂.mask i.val = true → b₂.cold i.val = true ∨ r₁ i.val = true)
    (r : ∀ k < b₂.tape.1, #(Bands.rows (Bands.colors n r₁) (Old.area n b₂.tape k)) ≤
      #(Bands.rows (Bands.colors n b₂.cold) (Old.area n b₂.tape k))+2)
    (q : 2*b₂.cut.1 + b₂.active.1 ≤ 16*(H₂*H₂))
    (c : Pack.Checked n b₂.upper) (l : Pack.Checked n b₂.tape)
    (y : Uses n b₂.upper M₁) (u : Uses n b₂.tape N₁)
    (m : Bounded M₁ n N₂) (t : Bounded N₁ n N₂) :
    Together n N₂ H₂ b₀ M₀ b₂ M₁ N₁ :=
  ⟨active_watched v w f dark,dormant_watched v z s g d r,
    (rowset _).trans (by have := w.few;omega),(rowset _).trans (by have := s.few;omega),
    c,l,y,u,m,t,w.slots,s.slots,w.space,by have := s.large;omega,w.bottom,q,v.inside⟩

variable (data₀ : Together n N₂ H₂ b₀ M₀ b₂ M₁ N₁)
include data₀

theorem Together.stored :
    b₂.high.table.1 ≤ 64*(H₂*H₂) ∧ b₂.low.table.1 ≤ 64*(H₂*H₂) ∧
    Margins b₂.raw N₂ H₂ M₀ := by
  have v := data₀.upper
  have u := data₀.lower
  have a : b₂.high.table.1 ≤ 4*#(Bands.rowSet n b₂.lit)+2+2*0+b₂.cut.1 := count_tier v
  have f : b₂.low.table.1 ≤ 4*#(Bands.rowSet n b₂.cold)+2+2*b₂.cut.1+b₂.active.1 := count_tier u
  have h := data₀.count
  have q : 0 < H₂*H₂ := by positivity
  have j := data₀.topSize
  have g := data₀.lowSize
  have t := data₀.hit
  have w := data₀.space
  exact ⟨by omega,by omega,
    margins data₀.route v u rfl rfl h data₀.shelf (by omega) v.size (by omega) j g
      (data₀.above.trans (by omega)) (data₀.below.trans (by omega))
      (by change 0+b₂.cut.1+b₂.cut.1+b₂.active.1 ≤ _;omega)⟩

theorem Together.short : Depths b₂ M₁ N₁ M₀ H₂ (logFactor (128*N₂)) := by
  have e : b₂.dim = n := data₀.upper.size
  have f : b₂.width = n := data₀.lower.size
  have a := data₀.shelf
  have b := data₀.count
  constructor
  · intro r
    have t := data₀.high
    have z := data₀.formerly
    have y := data₀.upper.layers
    rw [← e] at t z y
    apply compressed_ground (x:=(b₂.high,b₂.dim)) y t rfl _ z
    intro i c
    have w := data₀.upper.total ⟨i,(show i < b₂.dim from c).trans_eq e⟩
    exact w.trans (by omega)
  · intro r
    have t := data₀.low
    have z := data₀.earlier
    have y := data₀.lower.layers
    rw [← f] at t z y
    apply compressed_ground (x:=(b₂.low,b₂.width)) y t rfl _ z
    intro i c
    have w := data₀.lower.total ⟨i,(show i < b₂.width from c).trans_eq f⟩
    exact w.trans (by omega)
  · intro j q
    exact Nat.cast_le.mpr (logFactor_mono ((data₀.up j (q.trans_eq e)).trans (by omega)))
  intro j q
  exact Nat.cast_le.mpr (logFactor_mono ((data₀.down j (q.trans_eq f)).trans (by omega)))

set_option maxHeartbeats 1200000 in
theorem Together.dues (h : 0 < δ₂) :
    Dues b₂ (9/4+δ₂) M₀ H₂ (archivePrice δ₂ N₂ H₂ M₀) (logFactor (128*N₂)) := by
  have e : b₂.dim = n := data₀.upper.size
  have f : b₂.width = n := data₀.lower.size
  have t := data₀.space
  have pp : 0 < H₂*H₂ := Nat.mul_pos data₀.count data₀.count
  have a := data₀.above
  have b := data₀.below
  have u := data₀.hit
  obtain ⟨w,y,z⟩ := data₀.stored
  have top : Tariff (9/4+δ₂) (b₂.high,b₂.dim) M₀ H₂ (archivePrice δ₂ N₂ H₂ M₀) :=
    entry_cost (by linarith) ((NeZero.pos n).trans_eq e.symm) w
      (a.trans (by omega)) (show b₂.cut.1 ≤ _ from by omega) (show b₂.dim ≤ _ from by omega) (by omega)
  have low : Tariff (9/4+δ₂) (b₂.low,b₂.width) M₀ H₂ (archivePrice δ₂ N₂ H₂ M₀) :=
    entry_cost (by linarith) ((NeZero.pos n).trans_eq f.symm) y
      (b.trans (by omega)) (show b₂.active.1 ≤ _ from by omega) (show b₂.width ≤ _ from by omega) (by omega)
  have cost {q : ℕ} (p : q ≤ 128*N₂) := tiny δ₂ M₀ H₂ p
  have c : b₂.raw.count = b₂.upper.1 + b₂.tape.1 := rfl
  have m := z.depth
  refine ⟨(area_budget ..).trans top.area_le,by exact_mod_cast logFactor_pos _,
    cost (by omega),cost (by omega),cost (by omega),?_,?_,?_ ,
    ⟨?_,top.size,low.size,?_⟩,top,low,?_,?_,little _ _ (by omega) (by omega)⟩
  · have x := little δ₂ M₀ (N:=N₂) (H:=H₂) (k:=b₂.cut.1) (q:=b₂.upper.1+b₂.tape.1)
      (by omega) (by omega)
    rw [area,Nat.cast_add,mul_comm] at x
    exact x
  · refine edge_cost ?_ (show b₂.dim ≤ N₂ from by omega) a pp
    change #(Bands.rowSet b₂.dim b₂.lit) ≤ _
    rw [e];exact data₀.topSize
  · refine edge_cost ?_ (show b₂.width ≤ N₂ from by omega) b pp
    change #(Bands.rowSet b₂.width b₂.cold) ≤ _
    rw [f];exact data₀.lowSize
  · have p := little δ₂ M₀ (N:=N₂) (H:=H₂) (k:=b₂.active.1) (q:=b₂.raw.count)
      (by omega) (by omega)
    rw [area,mul_comm] at p;exact p
  · rw [Masks.Raw.gridTime,Masks.Raw.rowTime,← mul_assoc]
    exact price_scaled δ₂ M₀ (by change b₂.raw.plan.1 ≤ _;omega) (show b₂.dim ≤ _ from by omega)
      (by change b₂.raw.count ≤ _;omega)
  · exact price_scaled _ _ (by omega) (by omega) le_rfl
  exact price_scaled _ _ (by omega) (by omega) le_rfl

end NR15.Root.Rank
