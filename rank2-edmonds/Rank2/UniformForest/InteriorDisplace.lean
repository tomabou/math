import Rank2.UniformForest.InteriorFind
import Rank2.UniformForest.Prepay

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open OnlineAssets OnlineLocal

variable {P : Inner.Kit k} {Q : Internal.Solver d k}

@[macro_inline] def displace (e : Tools P c) (p : Fin k → Fin k) (hp : p=U.parent)
    (hc : 4096 ≤ c) : FF (Inner.inspect U P) c (3*k+2*price k+8410) := by
  have t := FF'.after (move e hc) (locate p hp (by omega))
  exact (((t.save EC.snd).bind (next:=id) (q:=fun i => Flow.send (V:=fun _ => Point k) i .fst)
    fun i => FF'.send i EC.fst)).pad (by omega)

private theorem construct_extra (k i t : ℕ) :
    (1+(2*i+64+t+1)+1)+(7+(3*k+2*i+8410)+1)+1 ≤ 3*k+4*i+t+8600 := by omega

@[macro_inline] def construct (e : Tools P c) (x : EC Q c t)
    (p : Fin k → Fin k) (hp : p=U.parent)
    (hc : 4096 ≤ c) : FF (Inner.construct U P Q) c (3*k+4*price k+t+8600) := by
  have hf := (feed d p hp (by omega)).seq x
  exact (FF'.keep hf (FF'.after
    ((EC.fst.seq EC.snd).pair (EC.snd.seq EC.snd)) (displace e p hp hc))).pad
    (construct_extra k (price k) t)

theorem fetch_lb (q : Circuit.Reader A (Key m (Channel p) Unit))
    (Z : Code A (Point d)) (σ : Fin k → Fin m) (j : Fin p)
    (h : K → ℕ) (y : A K) :
    k ≤ ((Inner.fetch Z q σ (.inl j) (.matrix (Inner.block q σ))).run h y).work := by
  have he : (∑ _i : Line k, (2:ℕ)) = k*2*2 := by simp [Line]
  refine (show k ≤ ∑ _i : Line k, (2:ℕ) by rw [he];omega).trans ?_
  simp only [Inner.fetch,Code.matrix,Code.run,Run.bind_work,Run.tab,Run.pure]
  refine (Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : Line k => 2)
    (g:=fun i => (∑ l : Unit, (((Inner.column q σ (.inl j) i l).run h y).work + 2)) + 2)
    (fun _ _ => Nat.le_add_left ..)).trans ?_
  omega

abbrev searchCost (m b t : ℕ) := 4*price m+t+b+8800

private theorem search_extra (b m t : ℕ) :
    b+4+6+(4*price m+t+8600)+1 ≤ searchCost m b t := by unfold searchCost; omega

@[macro_inline] def search (e : Tools P c) (x : EC Q c t)
    (s : Covers σ B) (j : Fin p)
    (v : Reader q c a) (z : EC Z c b)
    (p : Fin k → Fin k) (hp : p=(Component.subTree T s).parent)
    (hk : k ≤ m) (hc : a+4096 ≤ c) :
    FF (Inner.search Z q T s j P Q) (c+3) (searchCost m b t) := by
  have hf := fetch v z σ (.inl j) (block v σ (by omega)) (by omega)
  refine (FF'.prepaid (u:=3) (d:=4*price m+t+8600) hf
    (construct e x p hp (by omega)) ?_).pad (search_extra b m t)
  intro K _ _ h y
  have := fetch_lb q Z σ j h y
  have := price_mono hk
  omega

end Rank2.UniformForest.Interior
