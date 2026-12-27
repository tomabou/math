import WLMI.ThreadBits.SurveyBuffer
import WLMI.ThreadBits.SurveyEasy
import WLMI.ThreadBits.BufferPlain
import WLMI.Blocking.ThinBegin

/-! # Searches and merges on arbitrary comparison tables -/
noncomputable section
namespace WLMI.ThreadBits.Scanning.Orders
open WLMI.Ordering WLMI.Model
open WLMI.Twin (tree)
variable {K F B X : Type} [Field K] [DecidableEq K] [LinearOrder B]
  {k m n a b c t u : ℕ} {key : Comparator K F B n} {d : Fin n}
  {x y z : Twin.Tree}

theorem branch (hx : clean x) (hy : clean y) (hz : clean z) :
    clean (.branch x y z) := by rw [clean,hx,hy,hz]; rfl

theorem stream (hx : clean x) (hy : clean y) :
    clean (.stream n x y) := by rw [clean,hx,hy]; rfl

theorem fold (hx : clean x) (hy : clean y) :
    clean (.fold n x y) := by rw [clean,hx,hy]; rfl

theorem cast_rule {Y : Type} {f g : X → Y} {a : ℕ}
    (h : Model.Build K f a = Model.Build K g a) (p : Model.Build K g a) (he : f = g) :
    tree (h.mpr p).program = tree p.program := by
  subst f
  rfl

theorem pick (hk : clean (tree key.code.program)) :
    clean (tree (chooseCode key d).program) :=
  branch (branch rfl rfl (branch rfl rfl (clean.seq rfl hk))) rfl rfl

theorem merge (hk : clean (tree key.code.program)) :
    clean (tree (mergeCode key (m:=m) (k:=k) d).program) :=
  stream rfl (clean.seq rfl (pick hk))

def Simple (A : Routine key m t) := clean (tree A.code.program) = true

theorem Simple.limit {A : Routine key m t} (ha : Simple A) (ht : t ≤ u) :
    Simple (A.loosen ht) := ha

theorem Simple.combine {A : Routine key m t} {D : Routine key k u}
    (ha : Simple A) (hb : Simple D) (hk : clean (tree key.code.program)) :
    Simple (Ordering.combine key d A D) :=
  clean.seq (clean.pair rfl (clean.pair (clean.seq rfl ha) (clean.seq rfl hb))) (merge hk)

theorem transport (hn : m = k) (ht : t = u)
    {e : Routine key m t = Routine key k u}
    {D : Routine key k u} (h : Simple D) : Simple (e.mpr D) := by
  subst k u
  exact h

theorem balanced (hk : clean (tree key.code.program))
    (a : ℕ) (hp : 0 < m) (hm : m ≤ 2^a) :
    Simple (Ordering.order key d a hp hm) := by
  induction a generalizing m with
  | zero =>
    have : m = 1 := by rw [pow_zero] at hm; omega
    subst m
    rfl
  | succ a ih =>
    by_cases hn : m = 1
    · subst m; rfl
    · rw [pow_succ] at hm
      let c := m/2
      let e := m-c
      have ec : 0 < c := by unfold c; omega
      have ee : 0 < e := by unfold e c; omega
      have hc : c ≤ 2^a := by unfold c; omega
      have he : e ≤ 2^a := by unfold e c; omega
      have hx : m = c+e := by unfold e c; omega
      have p := Simple.combine (d:=d) (ih ec hc) (ih ee he) hk
      unfold Ordering.order
      simp only [Nat.recAux,dite_eq_right hn]
      apply transport hx (congrArg (fun w => 1500*(a+1+1)*w) hx)
      exact p.limit _

theorem sort (hk : clean (tree key.code.program)) (hn : 0 < n) :
    clean (tree (sortCode key hn).program) := by
  apply clean.seq rfl
  exact balanced hk _ _ _

theorem search {P : X → Fin n → Bool} (p : Build K (fun z : X × Fin n => P z.1 z.2) a)
    (hp : clean (tree p.program)) (h : ℕ) :
    clean (tree (Bisect.searchCode (F:=P) p h).program) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    exact clean.seq (clean.pair rfl (branch (clean.seq rfl (clean.option rfl rfl (clean.seq rfl hp))) rfl rfl)) ih

theorem bisect {P : X → Fin n → Bool} (p : Build K (fun z : X × Fin n => P z.1 z.2) a)
    (hp : clean (tree p.program)) (h : ℕ) :
    clean (tree (Bisect.code (F:=P) p h).program) := by
  apply clean.seq rfl
  exact search (P:=P) p hp _

theorem scatter {A : Buffer.Store K (Option (Fin m)) n (100*(a+1)*n) (100*(a+1))}
    (h : Buffers.Plain A) : clean (tree (Scatter.code A).program) :=
  clean.seq (fold (clean.seq rfl h.make) (clean.option rfl rfl (clean.seq rfl h.change))) h.unload

theorem place (hn : 0 < n) : clean (tree (Far.placeCode (K:=K) hn).program) :=
  scatter (Buffers.balanced _ _ _)

end WLMI.ThreadBits.Scanning.Orders
