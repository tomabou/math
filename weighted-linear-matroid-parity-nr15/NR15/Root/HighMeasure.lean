import NR15.Root.HighSetup

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical
open NR53.Phys NR53.Phys.Bands NR53.Front NR53.Branched.Rescan.Period
open NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F]
  {n N R h H L : ℕ} {x : Cabinet F} {i j : Fin n} {d : ℕ}

theorem duration_eq (s : Pile F) (r : ℕ) : Ridge.duration s r = lengthAt s r := by
  cases r with
  | zero => rfl
  | succ r => simp [Ridge.duration,Ridge.cell,lengthAt]

theorem head_eq (x : Cabinet F) (i : Fin n) (d : ℕ) :
    Ridge.tip (Ridge.deck n x) d i = Level.head x i d := by
  cases d with
  | zero => rfl
  | succ d => simp [Ridge.tip,Ridge.deck,Ridge.head,Ridge.tag,Ridge.cell,
      Level.head,Level.label,Level.depth,piles]; rfl

theorem zone_eq (p : Level.Sound n x) (g : i ∈ Level.cell x d j) :
    Ridge.zone (Ridge.deck n x) d i = Level.cell x d j := by
  have l : (Level.head x i d).val = j.val := (Level.head_eq p g.1).trans g.2
  ext k
  change (d ≤ Level.depth x k.val ∧ Ridge.tip (Ridge.deck n x) d k =
      Ridge.tip (Ridge.deck n x) d i) ↔ d ≤ Level.depth x k.val ∧ Level.label x k.val d = j.val
  rw [head_eq,head_eq]
  exact and_congr_right fun a => by rw [Fin.ext_iff,Level.head_eq p a,l]

theorem below (p : Level.Sound n x) (g : i ∈ Level.cell x d j)
    (h : d < Level.depth x j.val) : d < Level.depth x i.val := by
  have y := (Level.layers p.own p.order d).tree j ⟨i,g⟩
  have b : d+1 ≤ Level.depth x i.val :=
    (Level.step y y.here h).1 i g
  exact b

def weight (N R c h : ℕ) : Mouth.Scale := ((N,R),c,2*N*h)

theorem eq_scale (p : Level.Sound n x) (g : i ∈ Level.cell x d j) :
    NR15.Flag.Aux.scaled (N*L) (R*L) x (j,d) =
      Mouth.mass (weight N R (Level.count x) h) (Ridge.zone (Ridge.deck n x) d i)*L := by
  rw [zone_eq p g,Mouth.measure]
  unfold NR15.Flag.Aux.scaled black region weight
  dsimp only
  ring

theorem count_bound (p : Level.Sound n x)
    (v : ∀ i : Fin n, TrueDepth (x.2 i.val)) (w : h ≤ H) (a : Fin n) :
    #((nodes n x).filter fun b =>
      a ∈ region x b ∧ 2*(N*L)*(H+1) < NR15.Flag.Aux.scaled (N*L) (R*L) x b) ≤
      Meter.value (Meter.mark (weight N R (Level.count x) h)) (Ridge.deck n x) a := by
  let s := (nodes n x).filter fun b =>
      a ∈ region x b ∧ 2*(N*L)*(H+1) < NR15.Flag.Aux.scaled (N*L) (R*L) x b
  have item (b) (e : b ∈ s) := mem_filter.mp e
  have inside {b} (e : b ∈ s) : a ∈ Level.cell x b.2 b.1 :=
    Set.mem_toFinset.mp (item _ e).2.1
  have small {b} (e : b ∈ s) : b.2 < Level.depth x a.val :=
    below p (inside e) (mem_nodes.mp (item _ e).1).1
  have distinct : Set.InjOn (Prod.snd : Node n → ℕ) (↑s : Set (Node n)) := by
    rintro ⟨i,d⟩ hi ⟨j,e⟩ hj (f : d=e)
    subst e
    have u : i.val = j.val := (inside hi).2.symm.trans (inside hj).2
    rw [Fin.ext u]
  let g := weight N R (Level.count x) h
  have le (e : ℕ) (q : e ∈ s.image Prod.snd) :
      1 ≤ Meter.bill (Meter.mark g) (Ridge.deck n x) a e := by
    obtain ⟨⟨i,d⟩,m,rfl⟩ := mem_image.mp q
    have o : 2*N*h < Mouth.mass g (Ridge.zone (Ridge.deck n x) d a) := by
      have k := (item _ m).2.2
      rw [eq_scale (h:=h) p (inside m)] at k
      refine Nat.lt_of_mul_lt_mul_right (show 2*N*h*L < _*L from ?_)
      exact lt_of_le_of_lt (by rw [show 2*N*h*L = 2*(N*L)*h by ring]
                               exact Nat.mul_le_mul_left _ (w.trans (Nat.le_succ _))) k
    have t : Meter.mark g (Ridge.zone (Ridge.deck n x) d a) = 1 := ite_eq_left o
    change 1 ≤ Ridge.duration (x.2 a.val) d * Meter.mark g (Ridge.zone (Ridge.deck n x) d a)
    rw [t,mul_one,duration_eq]
    exact length_pos (v a) (small m)
  have sub : s.image Prod.snd ⊆ range (Ridge.high (Ridge.deck n x) a) := by
    intro b e
    obtain ⟨k,m,rfl⟩ := mem_image.mp e
    exact mem_range.mpr (small m)
  calc
    s.card = ∑ _ ∈ s.image Prod.snd, 1 := by simp [card_image_of_injOn distinct]
    _ ≤ ∑ d ∈ s.image Prod.snd, Meter.bill (Meter.mark g) (Ridge.deck n x) a d :=
      sum_le_sum le
    _ ≤ _ := sum_le_sum_of_subset sub

end NR15.Root.High
