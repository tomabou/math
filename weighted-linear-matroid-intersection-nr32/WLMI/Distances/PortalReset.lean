import WLMI.Arrays.Ranks

/-! # Small state passed from one phase to the next -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Portal
open Function Near Layer Three
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d h k l N : ℕ}
  {i j u v : Fin n} {e f : Fin (n+n)} {s t : Key}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}
  {U : Half.Part K n (n+n) d} {w : Wt (n+n)} {p : Prices n}
  {z : Tree n (n+n)}

abbrev Header (n : ℕ) := Labels n × Prices n × Layer.Order n (n+n) × Wt (n+n)
def head (v : Config K n (n+n)) : Header n :=
  (labels v.tab,v.1.2.1,v.1.2.2,v.2)
abbrev Header.labs (a : Header n) := a.1
abbrev Header.x (a : Header n) := a.2.1.1
abbrev Header.y (a : Header n) := a.2.1.2
abbrev Header.a (v : Header n) := v.2.2.1.1
abbrev Header.b (v : Header n) := v.2.2.1.2.1
abbrev Header.c (v : Header n) := v.2.2.1.2.2
abbrev Header.cost (v : Header n) := v.2.2.2

abbrev Refresh (n : ℕ) := Header n × Prices n × Wt (n+n)

def refresh (z : Refresh n) : Header n :=
  let V := newKey z.2.1.2 z.1.y z.1.b
  (z.1.labs,z.2.1,
    (newRow (n+n) V (newKey z.1.x z.2.1.1 z.1.a),newRow (n+n) V V,
      newCol z.1.labs.2 V (newKey z.1.cost z.2.2 z.1.c)),z.2.2)

open Model Model.Build
variable [DecidableEq K]

def priceKeys (z : Refresh n) :=
  (newKey z.2.1.2 z.1.y z.1.b,newKey z.1.x z.2.1.1 z.1.a,newKey z.1.cost z.2.2 z.1.c)
def keysCode : Build K (@priceKeys n) (200+300*n) := by
  apply Build.limit
  · unfold priceKeys
    apply pair
    · apply Build.seq (q := newCode)
        (f := fun z : Refresh n => (z.2.1.2,z.1.y,z.1.b))
      unfold Header.y Header.b; scalar
    · apply pair
      · apply Build.seq (q := newCode)
          (f := fun z : Refresh n => (z.1.x,z.2.1.1,z.1.a))
        unfold Header.x Header.a; scalar
      · apply Build.seq (q := newCode)
          (f := fun z : Refresh n => (z.1.cost,z.2.2,z.1.c))
        unfold Header.cost Header.c; scalar
  · ring_nf; omega

def refreshFee (n h : ℕ) := 50000*(n+1)*(h+1)
def refreshCode (G : Gear n N h k) : Build K (@refresh n) (refreshFee n h) := by
  have hn := G.pos
  have hh : n ≤ 2^h := by have := G.height; omega
  have hu : n+n ≤ 2^h := by have := G.height; omega
  apply Build.limit
  · apply Build.share (f := @priceKeys n)
      (g := fun z q => (z.1.1,z.2.1,
        (newRow (n+n) q.1 q.2.1,newRow (n+n) q.1 q.1,
          newCol z.1.1.2 q.1 q.2.2),z.2.2)) keysCode
    apply pair
    · scalar
    · apply pair
      · scalar
      · apply pair
        · apply pair
          · exact (pair (atom .snd).proj₁ (atom .snd).proj₂.proj₁).seq
              (Ranks.rowCode hn hh (n+n))
          · apply pair
            · exact (pair (atom .snd).proj₁ (atom .snd).proj₁).seq (Ranks.rowCode hn hh (n+n))
            · exact (pair (atom .fst).proj₁.proj₁.proj₂
                (pair (atom .snd).proj₁ (atom .snd).proj₂.proj₂)).seq
                (Ranks.columnCode hn hh (by omega) hu)
        · scalar
  · unfold refreshFee Ranks.rowFee Ranks.columnFee; ring_nf; omega

end WLMI.Portal
