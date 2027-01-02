import NR15.Root.TFOps

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.TF
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur NR15.Root.Loom NR15.Root.Seat

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V G : Finset I} {v : Seed F} {f g : I → F} {ρ : I → ℕ}
    {L M : List (Section I F)} {i j k : I} {a b m n d r q : ℕ}
    {A : Inventory F} {w : Label F} {x : Request F} {u : Kit F} {y : Package F}

local notation "sz" => Fintype.card I

variable (val : Valid K h f ρ G e χ p x)
    (h₀ : inked K h ρ e χ p x.2.1 L u)

include h₀ in
theorem unspent (j : I) : e j < u.2.1 := by
  obtain ⟨_,_,r⟩ := h₀
  exact (r.safe.ids _).trans_le r.safe.inc

include val h₀
theorem next_valid (v : Section.Cert K h (.first T i g))
    (c : M1.Tint χ p (.first T i g)) (b : Spells e (.first T i g) w) :
    Valid (within T K) (owner v.1 val.stars.idem) (cut T g) (here T ρ) ∅ (here T e)
      (here T χ) (here T p) (childArg x w u.2.1) := by
  have j : i ∈ T := v.atPin
  have a := v.2.1.norm
  rw [dot_axis] at a
  have d : End univ (cut T g) (axis F (⟨i,j⟩ : T)) :=
    ⟨on_axis (mem_univ _),by rw [dot_axis]; exact a⟩
  have q := filled_restrict v.2.2 (Subset.refl _) v.1 val.stars.idem
  rw [show castIn T T = univ from by ext; simp [castIn]] at q
  exact ⟨M1.slid val.stored val.stars v.1 b.1,
    val.stars.restrict v.1,fun k => b.2.2.2 _ k.property,
    fun _ => val.rank _,fun _ => val.amount _,fun _ => unspent h₀ _,
    rfl,val.grade.sub _,val.priced.sub _,
    ⟨χ i,fun j n => (c _ j.property n).1⟩,⟨p i,fun j n => (c _ j.property n).2⟩,
    fun j => val.ranked j.val,saturated q d,⟨_,d⟩⟩

theorem direct_ready (v : Section.Cert K h (.second S i : Section I F))
    (b : Spells e (.second S i : Section I F) w) :
    ∃ B, Admitted K h ρ e χ p u.2.1 (.second S i) B
      (prepare F (directArg x w u.2.1)) := by
  dsimp only [Seat.prepare,directArg]
  rw [b.2.2]
  exact direct_admitted (unspent h₀) val.stored.color val.amount val.stored.inj v b.1
    val.rank val.ranked

end NR15.Root.TF
