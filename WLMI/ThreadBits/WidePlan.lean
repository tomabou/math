import WLMI.ThreadBits.WidePack

/-! # Preparing the pivot slots and inserting the fixed zero padding -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.Model WLMI.Model.Build WLMI.Skin WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n m r : ℕ}

def specs (i : Fin (n+m)) : Build K (fun z : Pack K (n+m) r × Colors n × Vec K m =>
    (z.1,flags z.2.1 m,raw n z.2.2,Normalize.pack i r id (flags z.2.1 m)))
    (2000*(n+m+1)*(r+1)) := by
  let f := (pair (atom (.snd (X:=Pack K (n+m) r) (Y:=Colors n × Vec K m)) (K:=K)).proj₁
    (table (f:=fun _ (_ : Fin m) => false) (atom .no))).seq (catCode n m)
  let v := (pair (table (f:=fun _ (_ : Fin n) => (0:K)) (atom (.kzero) (K:=K)))
    (atom (.snd (X:=Pack K (n+m) r) (Y:=Colors n × Vec K m))).proj₂).seq (catCode n m)
  apply Build.limit
  · exact (pair (atom .fst) (pair f (pair v
      ((pair (table (f:=fun _ (j : Fin (n+m)) => j) (atom .snd)) f).seq (Normalize.packCode i)))))
  · ring_nf; omega

end WLMI.ThreadBits.Wide
end

mirror_code WLMI.ThreadBits.Wide.specs


noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Skin WLMI.Flag WLMI.PivotBits.TraceCheck
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d j : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}
variable {T : Kit K (n+m) r t}

theorem padding (n : ℕ) {x : Vec K m} (hx : Letters C.g x j) :
    Letters C.g (Skin.raw n x) j := by
  obtain ⟨q,hq,hq',eq⟩ := hx
  refine ⟨q,hq,hq',fun i => ?_⟩
  obtain ⟨i,rfl⟩ := (Flag.slot n m).surjective i
  cases i with
  | inl i =>
    change C.g.short j (q*Skin.raw n x (Flag.lo m i))
    rw [Skin.raw,Flag.cat_first]
    exact (mul_zero q).symm ▸ C.g.zero _
  | inr i =>
    change C.g.short j (q*Skin.raw n x (Flag.hi n i))
    rw [Skin.raw,Flag.cat_last]
    exact eq i

theorem specs_plain (i : Fin (n+m)) :
    plain (tree (specs (K:=K) (n:=n) (m:=m) (r:=r) i).program) = true := by
  apply fork
  · rfl
  · apply fork
    · rfl
    · apply fork
      · rfl
      · apply PivotBits.TraceCheck.cat
        · rfl
        · exact slots _

abbrev parts (C : Machine K) (n r m : ℕ) :=
  Twin.pair (Shape.pack C (n+m) r) (Twin.pair (Shape.colors n) (vec (Fin m) C.link))


theorem plan (ht : Ready C F T) (i : Fin (n+m)) (A : Pack K (n+m) r) (p : Colors n)
    (x : Vec K m) (ha : PackOK C.g j b A) (hx : Letters C.g x j) :
    Runs C (buildFee C F (n+m) r b j) (tree (Skin.planCode T i).program)
      ((parts C n r m).repr (A,p,x)) ((board C (n+m) r).repr (Skin.plan i A p x)) := by
  apply Runs.seq (y:=(baseIn C (n+m) r).repr (K:=ℚ)
    (A,flags p m,Skin.raw n x,Normalize.pack i r id (flags p m)))
  · exact ⟨C.free (specs_plain i),C.repr (p:=specs i)
      (Twin.Proofs.WLMI.ThreadBits.Wide.specs C.link i) (A,p,x)⟩
  · exact setup ht _ _ _ _ ha (padding n hx)

theorem planWhole (i : Fin (n+m)) (A : Pack K (n+m) r) (p : Colors n) (x : Vec K m)
    (ha : PackOK C.g j b A) (hx : Letters C.g x j) :
    Whole C (n+m) r b j (Skin.plan i A p x) :=
  setupWhole _ _ _ _ ha (padding n hx)

end WLMI.ThreadBits.Wide
