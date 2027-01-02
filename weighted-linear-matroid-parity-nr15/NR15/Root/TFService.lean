import NR15.Root.TFResult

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

theorem scaled (h : d ≤ logFactor (n+1)+2) : steps d + 6 ≤ scale n := by
  have t := Partition.log_positive n
  have v : logFactor (n+1) ≤ (logFactor (n+1))^6 := Nat.le_self_pow (by decide) _
  rw [steps,scale]
  omega

theorem Issued.reply (g : Issued K h f ρ G e χ p a d y)
    (t : d ≤ logFactor (n+1)+2) :
    ∃ W r, Reply K h f ρ G e χ p a W r y (scale n) := by
  obtain ⟨W,r,x,v⟩ := g.valid
  have q := scaled t
  have w : steps d ≤ scale n := by omega
  exact ⟨W,r,x,v,g.all.trans (Nat.mul_le_mul (Nat.le_succ _) w),
    g.blk.trans (Nat.mul_le_mul_left _ w),g.short.trans (Nat.mul_le_mul_left _ q),
    g.block.trans (Nat.mul_le_mul_left _ q),g.extra,g.dark⟩

theorem service : ∃ j, Sound F j := by
  refine ⟨serviceJob F,?_⟩
  intro I i₁ i₂ K h f ρ G e χ p x t n lim
  let N := Fintype.card I
  let d := Partition.level N+2
  have tz : bounded K x.2.2.1 d := ⟨fun _ => le_rfl,fun _ => Nat.le_succ _⟩
  have a : d ≤ logFactor (N+1)+2 := Nat.add_le_add_right (Partition.depth_le N) _
  have b : logFactor (N+1) ≤ logFactor (n+1) := Nat.log_mono_right (by unfold N; omega)
  obtain ⟨z,y,r,m,i,q,o,w⟩ := full_result t tz a le_rfl
  have v := external χ G a rfl
  have k := (Nat.add_le_add_right w 1).trans v
  have u : m ≤ fuel (source x.1.1.1).1 := by
    rw [t.stored.len]
    have f := k.trans (fuel_ok χ G)
    omega
  have l : fee G χ N ≤ fee G χ n :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 6))
  obtain ⟨W,r₁,z₁⟩ := o.reply (a.trans (Nat.add_le_add_right b _))
  have w₁ := k.trans l
  exact ⟨y,W,r₁,⟨(x,z),⟨rfl,(init F).mono i (by omega)⟩,
    (z,fuel (source x.1.1.1).1),⟨rfl,by omega⟩,(machine F).execute.mono (q.run u) (by omega)⟩,z₁⟩


end NR15.Root.TF
