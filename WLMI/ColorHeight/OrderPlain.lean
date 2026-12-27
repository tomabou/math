import WLMI.ThreadBits.BufferPlain
import WLMI.Blocking.ThinBegin

/-! # Searches and merges on arbitrary comparison tables -/
noncomputable section
namespace WLMI.ThreadBits.Orders
open WLMI.Ordering WLMI.Model
open WLMI.Twin (tree)
open WLMI.PivotBits.TraceCheck (plain cat fork choose)
variable {K F B X : Type} [Field K] [DecidableEq K] [LinearOrder B]
  {k m n a b c t u : ℕ} {key : Comparator K F B n} {d : Fin n}
  {x y z : Twin.Tree}

theorem branch (hx : plain x) (hy : plain y) (hz : plain z) :
    plain (.branch x y z) := by rw [plain,hx,hy,hz]; rfl

theorem stream (hx : plain x) (hy : plain y) :
    plain (.stream n x y) := by rw [plain,hx,hy]; rfl

theorem fold (hx : plain x) (hy : plain y) :
    plain (.fold n x y) := by rw [plain,hx,hy]; rfl

theorem cast_rule {Y : Type} {f g : X → Y} {a : ℕ}
    (h : Model.Build K f a = Model.Build K g a) (p : Model.Build K g a) (he : f = g) :
    tree (h.mpr p).program = tree p.program := by
  subst f
  rfl

theorem pick (hk : plain (tree key.code.program)) :
    plain (tree (chooseCode key d).program) :=
  branch (branch rfl rfl (branch rfl rfl (cat rfl hk))) rfl rfl

theorem merge (hk : plain (tree key.code.program)) :
    plain (tree (mergeCode key (m:=m) (k:=k) d).program) :=
  stream rfl (cat rfl (pick hk))

def Simple (A : Routine key m t) := plain (tree A.code.program) = true

theorem Simple.limit {A : Routine key m t} (ha : Simple A) (ht : t ≤ u) :
    Simple (A.loosen ht) := ha

theorem Simple.combine {A : Routine key m t} {D : Routine key k u}
    (ha : Simple A) (hb : Simple D) (hk : plain (tree key.code.program)) :
    Simple (Ordering.combine key d A D) :=
  cat (fork rfl (fork (cat rfl ha) (cat rfl hb))) (merge hk)

theorem transport (hn : m = k) (ht : t = u)
    {e : Routine key m t = Routine key k u}
    {D : Routine key k u} (h : Simple D) : Simple (e.mpr D) := by
  subst k u
  exact h

theorem balanced (hk : plain (tree key.code.program))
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

theorem sort (hk : plain (tree key.code.program)) (hn : 0 < n) :
    plain (tree (sortCode key hn).program) := by
  apply cat rfl
  exact balanced hk _ _ _

theorem search {P : X → Fin n → Bool} (p : Build K (fun z : X × Fin n => P z.1 z.2) a)
    (hp : plain (tree p.program)) (h : ℕ) :
    plain (tree (Bisect.searchCode (F:=P) p h).program) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    exact cat (fork rfl (branch (cat rfl (choose rfl rfl (cat rfl hp))) rfl rfl)) ih

theorem bisect {P : X → Fin n → Bool} (p : Build K (fun z : X × Fin n => P z.1 z.2) a)
    (hp : plain (tree p.program)) (h : ℕ) :
    plain (tree (Bisect.code (F:=P) p h).program) := by
  apply cat rfl
  exact search (P:=P) p hp _

theorem scatter {A : Buffer.Store K (Option (Fin m)) n (100*(a+1)*n) (100*(a+1))}
    (h : Buffers.Plain A) : plain (tree (Scatter.code A).program) :=
  cat (fold (cat rfl h.make) (choose rfl rfl (cat rfl h.change))) h.unload

theorem place (hn : 0 < n) : plain (tree (Far.placeCode (K:=K) hn).program) :=
  scatter (Buffers.balanced _ _ _)

end WLMI.ThreadBits.Orders
