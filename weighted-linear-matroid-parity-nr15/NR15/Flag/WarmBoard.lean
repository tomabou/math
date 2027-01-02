import NR15.Flag.LinerPrepared
import NR15.Flag.LinerEnter
import NR15.Flag.WarmReplay
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {a : Fold.Panel F} {U : Type} {job : Reprice.Task U N} {f : Fin m → U}
    {q q₀ q₁ : Fold.Slot x}

variable {δ : ℝ} {C : Relay.Solver F} {A : Matrix (Fin N) (Fin N) F}
    {r : Profile a x job f} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {V : Publication F N (Fin m)}
    {ξ σ τ : Mem ℕ} {code : Epoch.Codes}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {E : Pullback F N} {Ψ : ℕ → Dual F (Fin N → F)}
    {alt : Alt A} {clock₀ cut : ℕ}
    {Y₀ : Fin N → Fin N → F} {P Q : Mix.Reg F N}
    {z₀ : Mem Card} {Z : TagTree.Array} {G L₀ L₂ : Grid F} {M₀ : Mix.Shelf}
    {seed : Chamber.Cell F N m}

variable (env : Atlas δ C A r pay s V ξ σ τ code t₀ pick E Ψ alt R h S L J l clock₀)
    (ready₁ : Supply a p q V s E Ψ ξ Y₀ P Q code t₀ z₀ Z cut L₀)
    (first : Beat p q q₀ false 0)
    (skiff : Skiff a p q₀ s V E code t₀ pick z₀ Z Y₀ Q seed)
    (clear : Mix.Away P (Mix.armShelf seed.packet))
    (index₀ : Mix.Indexed M₀ P)
    (valid : Mix.consistent P)
    (old : Mix.Covers (Wedge.Form.val (matrixForm alt)) P P G)

local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "dock₀" => (Wharf.beginAt aim₀)
local notation "uid₀" => (fun i : Fin N => ξ i.val)
local notation "first₀" => (Sail.sailing a z₀ aim₀ q₀)
local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)
local notation "header₀" => (head survey₀ (lists x a) (S*h) l)
local notation "crew₀" => (Sail.peers p q s E ξ Q Y₀ agenda₀ pick)
local notation "list₀" => (Sail.listing survey₀)
local notation "form₀" => (Wedge.Form.val (matrixForm alt))
local notation "table₁" => (Mix.armShelf (Chamber.Cell.packet seed))
local notation "alias₁" => (cargo E seed)
local notation "join₁" => (Mix.union M₀ table₁)
local notation "pre₁" => (P ⊔ alias₁)
local notation "key₁" => (Splice.mark first₀)
local notation "aud₁" => (Splice.audience (Fold.book x,Fin.val q₀))
local notation "tests₁" => (Mix.Relabel.tests aud₁ table₁ key₁ L₀)
local notation "cover₁" => (Mix.Relabel.copy M₀ table₁ key₁ G)
local notation "new₁" => (Ramp.refill p q (Prod.fst code) t₀ 0 E seed)
local notation "stand₁" => (resting (Chamber.Cell.pivot seed) new₁)
local notation "inv₁" =>
  (Inv C A r pay s V ξ code t₀ pick E Ψ q crew₀ cut z₀ Z tests₁ seed J l header₀)

variable {d c : Bool} {v : Fin N → F}
variable {T₀ : Mem (Station.Node F N)} {D₀ : Mem (Station.Stroke F N)}
    {x₀ : State F}
    (init₁ : T₀ 0 = Ramp.refill p q code.1 t₀ 0 E seed)
local notation "all₁" => (Ramp.Rack.scope crew₀ 0 (Ridge.finish p q))
local notation "start₁" => ((header₀,live z₀ Z tests₁ seed,startup F (Chamber.Cell.packet seed)) : State F)
local notation "arg₁" => ((((agenda₀,Fin.val q),lists x a,S*h,l),Z,M₀,G,L₀) : Liner.Request F)
local notation "task₁" => (((Fold.book x,Fin.val q₀),(M₀,table₁),first₀,G,L₀) : Splice.Input F)

variable {U₀ : Mix.Reg F N}
    (room : ∀ c, (Mix.get M₀ c).1 + 2*Cloth.width code.1 R c ≤ S*Cloth.width code.1 R c)
local notation "rate₁" => (Liner.rate (Prod.fst code) R h S p q)
local notation "cells₁" => (Ridge.rows p q false)

include env ready₁ first skiff
include room
theorem Atlas.warm_ready :
    Liner.Ready arg₁ rate₁ := by
  have z := env.means
  have t : 1 ≤ (rate₁:ℝ) := by exact_mod_cast Liner.unit (q:=q) z
  have u := env.enclose ready₁ first skiff
  have h₁ := skiff.ready.pool env.dye u
  have a : ∀ c, (Mix.get M₀ c).1 ≤ S*Cloth.width code.1 R c :=
    fun c => (Nat.le_add_right _ _).trans (room c)
  have b : ∀ c, (Mix.get table₁ c).1 ≤ 2*Ridge.rows p q c := by
    intro c; rw [Ramp.Pocket.arm]
    exact (h₁ c).trans (by omega)
  have a' : ∀ c, (Mix.get join₁ c).1 ≤ S*Cloth.width code.1 R c := by
    intro c
    exact (Ramp.Pocket.joined _ _ c).trans ((Nat.add_le_add_left
      ((b c).trans (Nat.mul_le_mul_left _ (local_width z.dims z.dark p q c))) _).trans (room c))
  constructor
  · rw [env.request first skiff]
    exact ⟨t,fun c => Nat.cast_le.mpr (Liner.seen (q:=q) z a c),
      fun c => Nat.cast_le.mpr (Liner.here z b c),
      fun c => Nat.cast_le.mpr (Liner.area z a b c),
      fun c => Nat.cast_le.mpr (Liner.opposite z a' b c),Nat.cast_le.mpr (Liner.capped (q:=q) z),
      Nat.cast_le.mpr (Liner.trials (q₀:=q₀) z b)⟩
  · apply Nat.cast_le.mpr
    change Sail.count (Ridge.index x,q.val) ≤ _
    have e : Sail.count (Ridge.index x,q.val) = pos p q+1 := index_len p q
    rw [e]
    exact Liner.count_rows z ((slot_rows p q false).trans (Nat.mul_le_mul_right _ (by decide)))
  · rw [env.packet first skiff]
    exact Nat.cast_le.mpr (Liner.count_rows z ((skiff.ready.size u).trans
      (Nat.le_mul_of_pos_left _ (by decide))))
  · have plan := stocked (r₁':=r) env.stamp env.focus env.age env.cal env.inc env.dye ready₁.outside
      env.means.dims env.high ready₁.leaves env.worth env.keys ready₁.clean
    refine ⟨cells₁,plan.sized,?_⟩
    have e : (Liner.survey arg₁).2.1 = Ridge.finish p q := Sail.last
    rw [e,← Nat.cast_one (R:=ℝ),← Nat.cast_add,← Nat.cast_mul]
    apply Nat.cast_le.mpr
    have y := env.height q
    have hh := rows_pos p q false
    apply Liner.piece z
    refine (Nat.mul_le_mul (show Ridge.finish p q ≤ S*h by omega)
      (show cells₁+1 ≤ 2*cells₁ by omega)).trans ?_
    rw [show S*h*(2*cells₁) = 2*(S*h*cells₁) by ring]
    exact Nat.mul_le_mul_right _ (by decide)

end NR15.Flag.Aux.Vessel

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Warm
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

abbrev Pass (F : Type) := Liner.Request F × ℕ × Mem ℕ × Cassette.History F
abbrev Aboard (F : Type) := (Mix.Shelf × Grid F) × ℕ × State F

def count (a : Pass F) := (Sail.fill (Liner.order a.1) a.2.1).1

def direct (a : Pass F) := (a.1.2.2.1,a.1.2.2.2.1)

def prepare (a : Pass F) : (Mix.Shelf × Grid F) × Control F × State F :=
  let v := Liner.enter a.1
  (if count a = 0 then (v.1.1,v.1.2.2) else direct a,(count a,a.2.2),v.2)

def board (δ : ℝ) (a : Pass F) (b : Aboard F) (t : ℝ) :=
   (∃ s ≤ t, Liner.Ready a.1 s) ∧ a.2.1 ≤ Sail.count (Liner.order a.1) ∧
    b.1 = (prepare a).1 ∧ b.2.1 = count a ∧ ∃ s ≤ t, replay δ (prepare a).2 b.2.2 s

variable (x : ι → Pass F)
  (budget : Budget T) (bound : ∀ i, ((x i).2.1:ℝ) ≤ T i)

include budget bound in
theorem paid_count : Paid F x (count ∘ x) T := by
  have g : Fixed F (fun w : (Pass F × ℕ) × Sail.Table =>
      Sail.advance (Liner.order w.1.1.1).1 (Sail.trail (Liner.order w.1.1.1) w.1.2) w.2) := by circuit
  exact (Fixed.payScan (show Fixed F (fun u : Pass F => u.2.1) by circuit)
    (show Fixed F (fun _ : Pass F => Sail.blank) by
      exact (Fixed.num 0).pair (((Fixed.num 0).empty).pair
        (((Fixed.num 0).pair (Fixed.bit false)).empty))) g x budget bound).fst

theorem paid_board (e : 0 < δ) : Bill F (board (F:=F) δ) := by
  apply Bill.uniform
  intro I x y T p
  choose s f z using fun i => (p i).1
  have b : Budget T := fun i => (z i).trial.one.trans (f i)
  have r := Fixed.var.paid (F:=F) x b
  have k := paid_count x b fun i => (Nat.cast_le.mpr (p i).2.1).trans
    ((z i).count.trans (f i))
  have g := r.fst.seq ((Liner.paid_enter _ z).mono f)
  have pick : Fixed F (fun a : ℕ × (Mix.Shelf × Mix.Shelf × Grid F) × Pass F =>
      if a.1 = 0 then (a.2.1.1,a.2.1.2.2) else direct a.2.2) := by circuit
  have d : Paid F x (fun i => (y i).1) T := ((k.pair (g.fst.pair r)).thenFixed pick b).congr
    (fun i => (p i).2.2.1.symm)
  choose h l t using fun i => (p i).2.2.2.2
  have v := ((k.pair r.snd.snd).pair g.snd).seq (((paid_replay e).paid t).mono l)
  exact d.pair ((k.congr (fun i => (p i).2.2.2.1.symm)).pair v)
end NR15.Flag.Aux.Vessel.Warm
