import WLMI.Distances.PortalReset

/-! # Minimum incident prices, including the private unit columns -/
noncomputable section
namespace WLMI.LV.Jet
open Model
variable {K X Y : Type} [Field K] [DecidableEq K] {N l t a : ℕ}
  {f : Bits N l × X → Y}

def toss (A : Build K f t) : Jet K X Y :=
  ⟨_,bits N l,.seq (.pair (.atom .snd) (.atom .fst)) A.program⟩

theorem toss_ok (A : Build K f t) {x : X} {Q : Y → Prop}
    (h : Likely (fun w => Q (f (w,x))) a) :
    (toss A).Gives l x a (3+t) Q := by
  apply Likely.map h
  intro w hw
  obtain ⟨ha,hb⟩ := A.spec (w,x)
  simp only [Jet.run,toss,Cmd.run,Atom.ticks,addCost,ha]
  exact ⟨hw,Nat.add_le_add_left hb _⟩

@[simp] theorem toss_cost (A : Build K f t) : (toss A).cost = (bits N l).cost := rfl
end WLMI.LV.Jet

namespace WLMI.Portal
open Function Near Layer Three LV
open WLMI.Flag (partition untag)
variable {K : Type} [Field K] [DecidableEq K] {n d h k l N : ℕ}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}
  {U : Half.Part K n (n+n) d} {w : Wt (n+n)} {p : Prices n}

def raw (U : Half.Part K n (n+n) d) : Tab K n (n+n) :=
  fun i e => U.1 i ⬝ᵥ U.2 e

def patch (a : Lab (n+n) n) (x : Wt n) (z b : Wt (n+n)) (e : Fin (n+n)) : ℝ :=
  match a e with
  | none => b e
  | some i => min (z e) (x i)

theorem patch_ok (hv : Valid D (partition K n) S) (g : Fits S U) (x : Wt n) (z : Wt (n+n)) :
    patch (locate S.1.2) x z (reprice (raw U) x z) = reprice S.1.1 x z := by
  funext e
  cases he : locate S.1.2 e with
  | none =>
    have hu : S.2.2 (untag e).1 ≠ some e := by
      intro hj
      obtain ⟨i,hi⟩ := hv.back hj
      rw [locate_ok hv.ba hi] at he; contradiction
    simp only [patch,he,reprice,raw,fun i => g.dot i e hu]
  | some i =>
    have hi := locate_mem he
    obtain ⟨ha,hb⟩ := reprice_le S.1.1 x z e
    rw [patch,he]
    refine le_antisymm (le_reprice (min_le_left ..) ?_) (le_min ha (hb i (by simp [hv.ba _ _ hi])))
    intro j hj
    by_cases h : j = i
    · subst j; exact min_le_right ..
    · simp [hv.ba _ _ hi,h] at hj

open Model Model.Build

abbrev FixIn (n : ℕ) := Lab n (n+n) × Wt n × Wt (n+n) × Wt (n+n)
def patchFee (n h : ℕ) := 2000*(n+1)*(h+1)
def patchOne : Build K (fun z : (Lab (n+n) n × Wt n × Wt (n+n) × Wt (n+n)) × Fin (n+n) =>
    patch z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) 200 := by
  apply Build.limit
  · refine' (casesO (K := K)
      (p := fun z : (Lab (n+n) n × Wt n × Wt (n+n) × Wt (n+n)) × Fin (n+n) => z.1.1 z.2)
      (f := fun z => z.1.2.2.2 z.2)
      (g := fun z i => min (z.1.2.2.1 z.2) (z.1.2.1 i)) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · simp only [min_def]; scalar
    · intro z; unfold patch; cases z.1.1 z.2 <;> rfl
  · decide

def patchCode (G : Gear n N h k) : Build K (fun z : FixIn n =>
    patch (locate z.1) z.2.1 z.2.2.1 z.2.2.2) (patchFee n h) := by
  let T := Buffer.balanced (K := K) (X := Option (Fin n)) (m := n+n) h
    (by have := G.pos; omega) (by have := G.height; omega)
  apply Build.limit
  · exact (pair ((atom .fst).seq (Scatter.code T)) (atom .snd)).seq (table
      (f := fun z : Lab (n+n) n × Wt n × Wt (n+n) × Wt (n+n) =>
        patch z.1 z.2.1 z.2.2.1 z.2.2.2) patchOne)
  · unfold patchFee Scatter.cost; ring_nf; omega

variable (G : Gear n N h k)
def rows (G : Gear n N h k) : Near.Oracle K d n N h l :=
  Near.oracle G.pos (by have := G.space; omega) (by have := G.height; omega)

abbrev Shifted (K : Type) (n d : ℕ) := Header n × Half.Part K n (n+n) d × Prices n

def restore (z : Shifted K n d) (b : Wt (n+n)) : Header n :=
  refresh (z.1,z.2.2,patch (locate z.1.labs.1) z.2.2.1 z.1.cost b)

def restoreFee (n h : ℕ) := 200+patchFee n h+refreshFee n h
def restoreCode (G : Gear n N h k) : Build K (fun z : Shifted K n d × Wt (n+n) =>
    restore z.1 z.2) (restoreFee n h) := by
  apply Build.limit
  · unfold restore
    apply Build.seq (q := refreshCode G)
      (f := fun z : Shifted K n d × Wt (n+n) =>
        (z.1.1,z.1.2.2,patch (locate z.1.1.1.1) z.1.2.2.1 z.1.1.2.2.2 z.2))
    apply pair
    · scalar
    · apply pair
      · scalar
      · apply Build.seq (q := patchCode G)
          (f := fun z : Shifted K n d × Wt (n+n) =>
            (z.1.1.1.1,z.1.2.2.1,z.1.1.2.2.2,z.2))
        scalar
  · unfold restoreFee; omega

def prepare : Build K (fun z : Shifted K n d => (z.2.1,z.2.2.1,z.1.cost)) 60 := by
  apply Build.limit
  · unfold Header.cost; scalar
  · decide

def restart (G : Gear n N h k) (d l : ℕ) : Jet K (Shifted K n d) (Header n) :=
  ((Jet.toss (Half.renewCode (rows (K := K) (d := d) (l := l) G))).input prepare).carry.applyB
    (restoreCode G)

def startFee (n d h l : ℕ) := 60+(3+Half.renewFee n (n+n) d h l)+3+2+restoreFee n h

theorem restart_ok {v : Config K n (n+n)} (hv : Valid D (partition K n) v.tab)
    (g : Fits v.tab U) (p : Prices n) :
    (restart G d l).Gives l (head v,U,p) ((n+n)*(2*n)) (startFee n d h l)
      (fun y => y = head (reset (v,p,reprice v.tab.1.1 p.1 v.2))) := by
  let A := rows (K := K) (d := d) (l := l) G
  have h₁ := Half.renew_ok A (D := raw U) (V := U) (fun _ _ => rfl) p.1 v.2
  have h₂ := Jet.toss_ok (x := (U,p.1,v.2))
    (Q := fun y => y = reprice (raw U) p.1 v.2) (Half.renewCode A) h₁
  have h₃ := Jet.Gives.input (x := (head v,U,p)) prepare h₂
  apply Jet.Gives.applyB _ h₃.carry
  rintro ⟨_,_⟩ ⟨rfl,rfl⟩
  change refresh (head v,p,patch (locate v.tab.1.2) p.1 v.2 _) = _
  rw [patch_ok hv g]
  rfl

end WLMI.Portal
