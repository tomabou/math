import NR15.Ledge.Zone
import NR15.Shore.Levels
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ledge

open NR53 NR15.Root.High NR15.Root.High.Logbook
open Finset NR53.Skew NR53.Wedge NR53.Phys NR53.Phys.Bands
open NR53.Front NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
open NR15.Tangent NR15.Jetty
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k j o l a b t d s r : ℕ}
  {x y : Cabinet F} {f g h : Replace.Packet F} {i z : Fin n}
  {e : Fin m ↪ Fin n} {Z : Set (Fin n)} {pay cap : Fin n → ℕ}
  {u : NR15.Flag.Aux.Log} {σ : Fin n → Fin m}
  {fee v : Fin m → ℕ}
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
local notation "U" => Prod.fst f
local notation "C" => Logbook.count
local notation "L" => above f
local notation "gp" => Jetty.Gap f (rowBits n d) (· ∈ Z)
set_option maxHeartbeats 1000000

structure Route (e : Fin m ↪ Fin n) (f g h : Replace.Packet F) (d : ℕ) (Z : Set (Fin n))
    (pay : Fin n → ℕ) (cap : Fin n → ℕ) (v : Fin m → ℕ) : Prop where
  old : Marked n f f.1
  spread : ∀ k < f.1, Disjoint (Old.area n f k) Z →
    ∀ i ∈ Old.area n f k, ∀ j ∈ Old.area n f k, pay i = pay j
  pass : ∀ k < f.1, ∀ i ∈ Old.area n f k, Reach f d Z (pay i) k i → ∃ l, Course e f g k l
  code : ∀ i, cap (e i) = v i
  levels : Floors g h v 3

namespace Route
variable (w : Route e f g h d Z pay cap v)
include w

theorem shared (b₀ : k < U) (m₀ : i ∈ P k) (q : Good f d Z pay cap k i) (m₁ : z ∈ P k) :
    Good f d Z pay cap k z := by
  have r := q.2.1.free w.old
  rw [Good,←Logbook.rank w.old b₀ m₀ m₁,←w.spread k b₀ r i m₀ z m₁]
  refine ⟨q.1,q.2.1.move w.old m₁,?_⟩
  obtain ⟨l,p⟩ := w.pass k b₀ i m₀ q.2.1
  rw [p.zone] at m₀ m₁
  obtain ⟨i,y,rfl⟩ := m₀
  obtain ⟨j,t,rfl⟩ := m₁
  have := q.2.2
  rw [w.code,p.count _ y] at this
  rw [w.code,p.count _ t]
  exact w.levels.uniform p.right y (by decide) this j t

theorem all_good (a₀ : Exact f d Z pay cap u) (b₀ : Open n f u k) (m₀ : i ∈ P k) :
    Good f d Z pay cap k i := by
  obtain ⟨b,⟨z,y,r⟩⟩ := b₀
  exact w.shared b y ((a₀ k b z y).mp r) m₀

theorem permit (a₀ : Exact f d Z pay cap u) : Permit n f u Z := by
  refine ⟨fun {_} b i m => (a₀ _ b.1 i m).mpr (w.all_good a₀ b m),?_,
    fun {_} b i m => (w.all_good a₀ b m).1⟩
  rintro k ⟨b,z,y,r⟩
  exact ((a₀ k b z y).mp r).2.1.free w.old

theorem goes (a₀ : Exact f d Z pay cap u) (b₀ : Open n f u k) : ∃ l, Course e f h k l := by
  obtain ⟨b,⟨z,y,r⟩⟩ := b₀
  have p := (a₀ k b z y).mp r
  obtain ⟨l,q⟩ := w.pass k b z y p.2.1
  rw [q.zone] at y
  obtain ⟨i,y,rfl⟩ := y
  have := p.2.2
  rw [w.code,q.count i y] at this
  obtain ⟨t,b₁⟩ := w.levels.link q.right y this
  exact ⟨t,q.after b₁ ⟨_,y⟩⟩
end Route


end NR15.Ledge
