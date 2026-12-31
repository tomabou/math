import NR53.WideLabBoardReady
import NR53.FlipSelectPay
import NR53.LedgerAt
import NR53.Charge

/-! Scatter each recovered real identifier to both original legs and then read at current addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}
variable {d : Desk F} {w₀ : J → Desk F}
variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}
open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}
open Elim
variable {M₀ : Form F (Fin (span n) → F)} {y₁ y₂ : Fin (span n)}
open Branched.Rescan.Period.Hidden
variable {δ : ℝ} {X₁ : Type} [Fintype X₁] {τ₁ : Reprice.Task X₁ n}
  {W₀ : Fin n → Fin n → F} {M₁ : (Fin n → F) →ₗ[F] (Fin n → F)}
  {E₁ : (Fin n → F) ≃ₗ[F] (Fin n → F)} {board₀ : Flip.Board F}
variable {mask : Mem Bool} {x₁ : Desk F × Flip.Board F}
  {G₂ : Form F (Fin (span n) → F)} {σ' : Fin (span n) → Bool}
  {u₃ : Fin (span n)} {X₂ : List (Fin (span n))}
  {K₁ : Form F (Fin m → F)} {N η : ℕ} {n₀ r₂ η₀ N₀ : J → ℕ}
  {u₂ : J → Tables} {x₂ : J → Cabinet F} {b₂ : J → Flip.Board F}
  {d₂ : J → Desk F} {a₃ : Tables} {mask₂ : J → Mem Bool}
open Substitute Substitute.Pool
variable {S₃ : NR53.Selection r} {τ₃ : Reprice.Task (Ordinary.Name p₁ S₃) n}
  {addr : Addr} {solver : Code F (Blocks.Task F) IDs}

def scatterTags (p : ℕ) (v : Addr) (u : IDs) :=
  (scatter v.1 u p,scatter (addr2 p v) u p)

def markTags (d : Desk F) (a : IDs × IDs) :=
  tab false d.1.2.2.1 (fun i => a.1 (d.log.route.2.1 i) || a.2 (d.log.route.2.1 i))

def supportAt (d : Desk F) (p : ℕ) (v : Addr) (u : IDs) := markTags d (scatterTags p v u)

def tagMask (solver : Code F (Blocks.Task F) IDs) (d : Desk F) (v : Addr) :=
  supportAt d d.2.1.2 v (solver.run d.task).1

theorem tagged (z : Branched.Names (Branched.layout τ₃) addr) (i : Fin n) (l : IDs) :
    ((scatterTags p₁ addr l).1 i.val || (scatterTags p₁ addr l).2 i.val) = true ↔
      i ∈ footprint (Branched.ticket τ₃) (Pool.chosen p₁ l) := by
  simp only [scatterTags,Bool.or_eq_true,scatter_spec]
  constructor
  · rintro (⟨k,t,m,j⟩|⟨k,t,m,j⟩)
    · have e : (Branched.layout τ₃).leg (⟨k,t⟩,false) = i := Fin.ext ((z.tip _).symm.trans j)
      refine ⟨⟨k,t⟩,mem_filter.mpr ⟨mem_univ _,m⟩,?_⟩
      rw [← e]
      change τ₃.name _ = Sum.inl _
      simp [Branched.layout,Reprice.Task.name]
    rw [addr2,tab_in _ _ t] at j
    have e : (Branched.layout τ₃).leg (⟨k,t⟩,true) = i := Fin.ext ((z.other _).symm.trans j)
    refine ⟨⟨k,t⟩,mem_filter.mpr ⟨mem_univ _,m⟩,?_⟩
    rw [← e]
    change τ₃.name _ = Sum.inl _
    simp [Branched.layout,Reprice.Task.name]
  rintro ⟨k,c,h⟩
  have m : l k.val = true := (mem_filter.mp c).2
  change τ₃.name i = Sum.inl k at h
  rcases τ₃.pairs i h with rfl|rfl
  · exact .inl ⟨_,k.isLt,m,z.tip k⟩
  exact .inr ⟨_,k.isLt,m,by rw [addr2,tab_in _ _ k.isLt];exact z.other k⟩

theorem Closing.ticket_mask (h₀ : Closing d e B D k σ H)
    (g : d.2.1.2 = p₁) (z : Branched.Names (Branched.layout τ₃) addr)
    (p : ∀ i, i ∈ Z₀ ↔ i ∈ hit solver d (Branched.ticket τ₃) e) :
    ∀ i : Fin m, tagMask solver d addr i.val = true ↔ i ∈ Z₀ := by
  intro i
  rw [tagMask,g,supportAt,markTags,h₀.board.size,tab_in _ _ i.isLt,
    h₀.stored.link.label,tagged z,p]
  rfl

/-! The D.3 support mask takes one pass through the labels and current axes. -/
theorem paid_scatterTags {p : J → ℕ} {v : J → Addr} {u : J → IDs}
    (b : Budget T) (h : ∀ i, (p i:ℝ) ≤ T i) :
    Paid F (fun i => (p i,v i,u i)) (fun i => scatterTags (p i) (v i) (u i)) T := by
  let x := fun i => (p i,v i,u i)
  let a := Paid.input (F:=F) (a:=x) (T:=T)
  let z := Fixed.var (F:=F) (X:=(ℕ × Addr × IDs) × ℕ)
  let y := z.fst.snd.fst
  have g : Paid F x (fun i => addr2 (p i) (v i)) T :=
    Fixed.left.payTab (Fixed.num 0) (y.snd.fst.get (y.fst.get z.snd)) x b h
  exact (((a.snd.fst.fst.pair a.snd.snd).pair a.fst).seq (paid_scatter _ _ _ b h)).pair
    (((g.pair a.snd.snd).pair a.fst).seq (paid_scatter _ _ _ b h))

theorem paid_supportAt (d : J → Desk F) (v : J → Addr) (u : J → IDs)
    (b : Budget T) (h : ∀ i, ((d i).2.1.2:ℝ) ≤ T i)
    (g : ∀ i, ((d i).1.2.2.1:ℝ) ≤ T i) :
    Paid F (fun i => (d i,v i,u i)) (fun i => supportAt (d i) (d i).2.1.2 (v i) (u i)) T := by
  let a := Paid.input (F:=F) (a:=fun i => (d i,v i,u i)) (T:=T)
  have y := (a.fst.snd.fst.snd.pair a.snd).seq (paid_scatterTags b h)
  let z := Fixed.var (F:=F) (X:=(Desk F × IDs × IDs) × ℕ)
  let r := z.fst.fst.fst.fst.fst.snd.fst.get z.snd
  exact (a.fst.pair y).seq (Fixed.left.fst.snd.snd.fst.payTab (Fixed.bit false)
    ((z.fst.snd.fst.get r).either (z.fst.snd.snd.get r)) _ b g)

/-! The all-leaf transcript, including the logarithmic factors, is within one exit budget. -/
def taskRate (δ : ℝ) (η N : ℕ) := Recovery.target δ (64*η^12) (4096*N)

theorem task_bound (u : 0 < δ) (t : δ ≤ 1/2) (p : 0 < η) (v : η^12 ≤ N) :
    taskRate δ η N ≤ 1000000000 * entryFee δ η N 15 := by
  have a : (64:ℝ)^(5/4+δ) ≤ 64^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num;linarith)
  have b : (logFactor (64*η^12):ℝ) ≤ logFactor (200*N) :=
    Nat.cast_le.mpr (logFactor_mono (by omega))
  have w : (logFactor (4096*N):ℝ) ≤ 22*(logFactor (200*N):ℝ) := by
    exact_mod_cast logFactor_scale (by omega : 4096*N ≤ 21*(200*N))
  rw [← plain_rate _ p,wideTime,show 9/4+δ-1 = 5/4+δ by ring]
  refine (target_plain δ (64*η^12) (4096*N)).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,
    Real.mul_rpow (by norm_num) (by positivity)]
  calc
    _ ≤ (64^2 * ((η^12:ℕ):ℝ)^(5/4+δ)) * (4096*N) * (logFactor (200*N):ℝ) *
        (22*logFactor (200*N)) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right a (by positivity)) (by positivity))
        b (by positivity) (by positivity)) w (by positivity) (by positivity)
    _ = 369098752 * (((((η^12:ℕ):ℝ)^(5/4+δ)) * N) * (logFactor (200*N):ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

structure Admit (d : Desk F) (solver : Code F (Blocks.Task F) IDs)
    (c η N : ℕ) (δ : ℝ) : Prop where
  one : 0 < η
  wide : η^12 ≤ N
  width : (d.width:ℝ) ≤ taskRate δ η N
  count : (d.2.1.2:ℝ) ≤ taskRate δ η N
  size : (d.1.2.2.1:ℝ) ≤ taskRate δ η N
  grid : (d.screen.slots.1:ℝ) * (d.width+1:ℝ) ≤ taskRate δ η N
  work : ((solver.run d.task).2:ℝ) ≤ c * taskRate δ η N

/-! Count all real label and board probes used by the adaptive support solver. -/
theorem Closing.allowEntry {c₁ : ℕ} (h₀ : Closing d e B D k σ H)
    (u : 0 < δ) (p : 0 < η) (v : η^12 ≤ N) (w : n ≤ 200*N) (y : d.2.1.2 ≤ 4096*N)
    (rank : tally σ + 4*Fintype.card V + 1 ≤ 16*η^12)
    (a : ((solver.run d.task).2:ℝ) ≤ c₁ * taskRate δ η N) :
    Admit d solver c₁ η N δ := by
  have s : 0 < η^12 := pow_pos p _
  have z : (64*(η^12:ℕ):ℝ)*(4096*(N:ℝ)) ≤ taskRate δ η N := by
    exact_mod_cast target_area (m:=64*η^12) (N:=4096*N) u (by omega)
  have b : (n+1:ℝ)*(tally σ+1:ℝ) ≤ taskRate δ η N := by
    rw [mul_comm]
    exact (mul_le_mul (by exact_mod_cast (show tally σ+1 ≤ 64*η^12 by omega))
      (by exact_mod_cast (show n+1 ≤ 4096*N by omega)) (by positivity) (by positivity)).trans z
  have m₀ : m ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  have c : (4096*(N:ℝ)) ≤ taskRate δ η N :=
    (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (show 1 ≤ 64*η^12 by omega))).trans z
  obtain ⟨w₀,h⟩ := h₀.charges le_rfl
  refine ⟨p,v,w₀.trans b,le_trans ?_ c,?_,h.trans b,a⟩
  · exact_mod_cast y
  rw [h₀.board.size]
  exact le_trans (by exact_mod_cast (show m ≤ 4096*N by omega)) c

theorem paid_tagMask {c₁ : ℕ} (e : 0 < δ) (t : δ ≤ 1/2) (a : J → Addr)
    (q : ∀ i, Admit (d₂ i) solver c₁ (η₀ i) (N₀ i) δ) :
    Paid F (fun i => (d₂ i,a i)) (fun i => tagMask solver (d₂ i) (a i))
      (fun i => entryFee δ (η₀ i) (N₀ i) 15) := by
  let U := fun i => taskRate δ (η₀ i) (N₀ i)
  have b : Budget U := by
    intro i
    have g := pow_pos (q i).one 12
    have w := (q i).wide
    exact target_one e (by omega) (by omega)
  have p := paid_task d₂ b (fun i => (q i).width) (fun i => (q i).grid)
  have v : Paid F d₂ (fun i => (solver.run (d₂ i).task).1) U :=
    p.seq ⟨solver,c₁,fun i => ⟨rfl,(q i).work⟩⟩
  let x := Paid.input (F:=F) (a:=fun i => (d₂ i,a i)) (T:=U)
  refine ((x.fst.pair (x.snd.pair (x.fst.seq v))).seq
    (paid_supportAt d₂ a _ b (fun i => (q i).count) (fun i => (q i).size))).grow
      1000000000 (fun i => ?_)
  rw [Nat.cast_ofNat]
  exact task_bound e t (q i).one (q i).wide

/-! The physical D.3 and D.4 return includes its real tag set and both board masks. -/
theorem label_count (τ : Reprice.Task (Ordinary.Name p₁ S₃) n) : p₁ ≤ n := by
  let y := fun i : Fin p₁ => (Branched.layout τ).leg (i,false)
  have z : Function.Injective y := fun _ _ e =>
    congrArg Prod.fst ((Branched.layout τ).pair e)
  simpa using Fintype.card_le_of_injective y z

abbrev Returned (F : Type) := IDs × Mem Bool × Output F
def recoverBoards (solver : Code F (Blocks.Task F) IDs) (n r : ℕ) (x : Cabinet F)
    (a : Tables) (b : Flip.Board F) (d : Desk F) (v : Addr) : Returned F :=
  let m := tagMask solver d v
  ((solver.run d.task).1,m,rescued n r x a b d m)

structure Authorized (n r η N : ℕ) (x : Cabinet F) (a : Tables) (b : Flip.Board F)
    (d : Desk F) (v : Addr) (solver : Code F (Blocks.Task F) IDs) (c₁ : ℕ) (δ : ℝ) : Prop where
  first : Admit d solver c₁ η N δ
  last : Permit n r η N x a b d (tagMask solver d v) δ

end Ledger

end NR53.Wedge.Spin.Deferred
