(** Platt's delayed recurrence and its exceptional indices under a change of depth.
    Dependencies: the unit-lag ordering and triangular-zone results of Pierre
    Letouzey, Hofstadter library, commit de2bc29a0b3a7dc1f57baf1131353856ee74ddf7. *)
From Coq Require Import Arith Lia List.
From Hofstadter Require Import MoreLib.MoreFun MoreLib.MoreList GenFib GenG DirectGrowth.

Module PlattOrder.

Definition increment p q := f p q - f p (q-1).
Definition delayed p k n := k * f p (n/k) + (n mod k) * increment p (n/k).

Lemma block p k q r : r < k ->
  delayed p k (k*q+r) = k*f p q + r*increment p q.
Proof.
 intros Hr. unfold delayed. replace (k*q+r) with (r+q*k) by lia.
 rewrite Nat.div_add, Nat.Div0.mod_add, Nat.div_small, Nat.mod_small by lia.
 now rewrite Nat.add_0_l.
Qed.

Lemma inc_step p q : increment p q <= 1 /\
  f p q = f p (q-1) + increment p q.
Proof.
 unfold increment. destruct q as [|n]; [change (0 <= 1 /\ 0=0+0); lia|].
 replace (S n-1) with n by lia. generalize (f_step p n); lia.
Qed.

Lemma small p k r : r<k -> delayed p k r = 0.
Proof.
 intros Hr. replace r with (k*0+r) at 1 by lia. rewrite block by auto.
 unfold increment. rewrite f_k_0. lia.
Qed.

Lemma iter_small p k j r : r<k -> 0<j -> Nat.iter j (delayed p k) r = 0.
Proof.
 intros Hr Hj. destruct j; [lia|]. rewrite iter_S, small by lia.
 induction j; [reflexivity|]. change (delayed p k (Nat.iter j (delayed p k) 0) = 0).
 rewrite IHj by lia. apply small; lia.
Qed.

Lemma iter_block p k j q r : r<k -> 0<q ->
  Nat.iter j (delayed p k) (k*q+r) =
  k*fs p j q + r*(fs p j q - fs p j (q-1)).
Proof.
 intros Hr Hq. destruct q as [|q]; [lia|]. replace (S q-1) with q by lia.
 induction j as [|j IH].
 - change (k*S q+r=k*S q+r*(S q-q)). replace (S q-q) with 1 by lia. lia.
 - change (delayed p k (Nat.iter j (delayed p k) (k*S q+r)) =
           k*f p (fs p j (S q)) + r*(f p (fs p j (S q))-f p (fs p j q))).
   rewrite IH. destruct (fs_step p j q) as [E|E]; rewrite E.
   + rewrite !Nat.sub_diag, !Nat.mul_0_r. rewrite block by lia. lia.
   + replace (S (fs p j q)-fs p j q) with 1 by lia. rewrite Nat.mul_1_r.
     rewrite block by lia. unfold increment. replace (S (fs p j q)-1) with (fs p j q) by lia.
     reflexivity.
Qed.

Theorem delayed_rec p k n : 0<p -> 0<k ->
  delayed p k (n+k) + Nat.iter p (delayed p k) n = n+k.
Proof.
 intros Hp Hk. set (q:=n/k). set (r:=n mod k).
 assert (E:n=k*q+r) by (unfold q,r; apply Nat.div_mod; lia).
 assert (Hr:r<k) by (unfold r; apply Nat.mod_upper_bound; lia).
 rewrite E. replace (k*q+r+k) with (k*S q+r) by lia. rewrite block by lia.
 destruct q as [|q].
 - rewrite Nat.mul_0_r, Nat.add_0_l, iter_small by lia. unfold increment.
   replace (1-1) with 0 by lia. rewrite f_k_1, f_k_0. lia.
 - rewrite iter_block by lia.
   replace (S q-1) with q by lia. unfold increment.
   replace (S (S q)-1) with (S q) by lia.
   pose proof (f_eqn_S p (S q)) as A. pose proof (f_eqn_S p q) as B.
   pose proof (f_step p (S q)) as C. pose proof (fs_step p p q) as D.
   assert (H:(f p (S (S q))-f p (S q))+(fs p p (S q)-fs p p q)=1) by lia.
   nia.
Qed.

Lemma delayed_le p k n : 0<k -> delayed p k n <= n.
Proof.
 intros Hk. pose proof (Nat.div_mod n k ltac:(lia)) as Hdiv.
 pose proof (inc_step p (n/k)) as [Hinc _]. pose proof (f_le p (n/k)).
 unfold delayed. nia.
Qed.

Definition satisfies p k (a:nat->nat) :=
  (forall n, n<k -> a n=0) /\ (forall n, a(n+k)=n+k - Nat.iter p a n).

Theorem delayed_satisfies p k : 0<p -> 0<k -> satisfies p k (delayed p k).
Proof.
 intros Hp Hk. split; [apply small|]. intro n. pose proof (delayed_rec p k n Hp Hk); lia.
Qed.

Theorem unique_delayed p k a : 0<p -> 0<k -> satisfies p k a -> forall n, a n = delayed p k n.
Proof.
 intros Hp Hk [Ha Hr] n. induction n as [n IH] using lt_wf_ind.
 destruct (Nat.lt_ge_cases n k) as [E|E]; [rewrite Ha,small by lia; reflexivity|].
 set (m:=n-k). assert (Em:m+k=n) by (unfold m; lia).
 assert (Ei:Nat.iter p a m = Nat.iter p (delayed p k) m).
 { apply iter_ext_bounded. { intro; apply delayed_le; auto. }
   intros x Hx. apply IH. lia. }
 specialize (Hr m). pose proof (delayed_rec p k m Hp Hk) as Hd.
 rewrite Em,Ei in Hr. rewrite Em in Hd. lia.
Qed.

Lemma gap_before p n : 0<p -> n<=quad p ->
  (f p n < f (p+1) n <-> exists i, 1<=i /\ n=p+2+triangle i).
Proof.
 intros Hp Hn. destruct (Nat.lt_ge_cases n (p+3)) as [Hsmall|Hbig].
 - pose proof (F_low_eq p n ltac:(lia)) as E.
   split; [lia|]. intros [i [Hi H]]. pose proof (triangle_aboveid i). lia.
 - destruct (triangle_inv (n-p-2)) as [i [Hlo Hhi]].
   destruct (Nat.eq_dec (n-p-2) (triangle i)) as [E|E].
   + pose proof (Fk_FSk_triangle_diff_1 p n ltac:(lia) ltac:(lia) (ex_intro _ i E)) as D.
     split; [intros _; exists i|lia]. split; [destruct i; [cbn in E; lia|lia]|lia].
   + assert (Hnone:forall j, n-p-2 <> triangle j).
     { intros j J. rewrite J in Hlo,Hhi. apply <- triangle_mono_iff in Hlo.
       apply <- triangle_str_mono in Hhi. assert (j=i) by lia. subst; contradiction. }
     pose proof (Fk_FSk_triangle_diff_0 p n ltac:(lia) ltac:(lia) Hnone) as D.
     split; [lia|]. intros [j [_ Hj]]. specialize (Hnone j). lia.
Qed.

Lemma triangular_neighbors i j : 1<=i -> triangle j <> triangle i + 1.
Proof.
 intros Hi E. destruct (Nat.le_gt_cases j i) as [H|H].
 - apply triangle_mono in H. lia.
 - assert (Hj:S i <= j) by lia. apply triangle_mono in Hj. rewrite triangle_succ in Hj. lia.
Qed.

Lemma cutoff p : quad p = triangle (S p) + 2*p+2.
Proof.
 unfold quad. replace (p+3) with (S (S (S p))) by lia.
 rewrite !triangle_succ. lia.
Qed.

Lemma returns_to_equality p q : 0<p ->
  (f p q = f (p+1) q /\ f p (q-1)<f (p+1) (q-1) <->
    exists i, 1<=i<=p+1 /\ q=p+3+triangle i).
Proof.
 intros Hp. split.
 - intros [Eq Hprev].
   assert (Hq:q<=quad p).
   { destruct (Nat.le_gt_cases q (quad p)); auto. pose proof (F_grows_strict p q ltac:(lia)); lia. }
   destruct ((proj1 (gap_before p (q-1) Hp ltac:(lia))) Hprev) as [i [Hi E]].
   exists i. assert (Hmax:i<=p+1).
   { destruct (Nat.le_gt_cases i (p+1)); auto.
     assert (Hj:S (S p)<=i) by lia. apply triangle_mono in Hj.
     rewrite triangle_succ in Hj. rewrite cutoff in Hq. lia. }
   split; [lia|lia].
 - intros [i [[Hi Hmax] E]]. pose proof (triangle_mono i (S p) ltac:(lia)) as Ht.
   assert (Hq:q<=quad p) by (rewrite cutoff; lia).
   assert (Hprev:f p (q-1)<f (p+1) (q-1)).
   { apply (proj2 (gap_before p (q-1) Hp ltac:(lia))). exists i; lia. }
   split; [|assumption]. pose proof (F_grows p q) as Hord.
   destruct (Nat.eq_dec (f p q) (f (p+1) q)); auto.
   assert (Hd:f p q < f (p+1) q) by lia.
   destruct ((proj1 (gap_before p q Hp Hq)) Hd) as [j [_ J]].
   pose proof (triangular_neighbors i j Hi); lia.
Qed.

Lemma reversal_boundary p k q r : r<k ->
  (delayed (p+1) k (k*q+r) < delayed p k (k*q+r) <->
    0<r /\ f p q=f (p+1) q /\ f p (q-1)<f (p+1) (q-1)).
Proof.
 intros Hr. rewrite !block by lia.
 pose proof (inc_step p q) as [D1 E1]. pose proof (inc_step (p+1) q) as [D2 E2].
 pose proof (F_grows p q) as M. pose proof (F_grows p (q-1)) as Mp.
 destruct (Nat.eq_dec (f p q) (f (p+1) q)) as [Eq|Hne].
 - rewrite Eq. destruct (increment p q) as [|[|z]]; try lia;
   destruct (increment (p+1) q) as [|[|w]]; try lia;
   rewrite ?Nat.mul_0_r, ?Nat.mul_1_r; lia.
 - assert (Hdiff:f p q+1<=f (p+1) q) by lia.
   pose proof (Nat.mul_le_mono_l _ _ k Hdiff) as Hbase.
   assert (Hoff:r*increment p q<=r) by nia.
   rewrite Nat.mul_add_distr_l, Nat.mul_1_r in Hbase. lia.
Qed.

Theorem reversal_indices p k q r : 0<p -> r<k ->
  (delayed (p+1) k (k*q+r) < delayed p k (k*q+r) <->
   0<r /\ exists i, 1<=i<=p+1 /\ q=p+3+triangle i).
Proof.
 intros Hp Hr. rewrite reversal_boundary by auto. rewrite returns_to_equality by auto.
 reflexivity.
Qed.

Theorem reversal_amount p k q r : r<k ->
  delayed (p+1) k (k*q+r)<delayed p k (k*q+r) ->
  delayed p k (k*q+r)=delayed (p+1) k (k*q+r)+r.
Proof.
 intros Hr H. apply reversal_boundary in H as [_ [E D]]; auto.
 pose proof (inc_step p q) as [D1 E1]. pose proof (inc_step (p+1) q) as [D2 E2].
 assert (increment p q=1 /\ increment (p+1) q=0) as [A B] by lia.
 rewrite !block by auto. rewrite E,A,B. lia.
Qed.

Theorem reversal_for_recurrences p k a b : 0<p -> 0<k ->
  satisfies p k a -> satisfies (p+1) k b -> forall q r, r<k ->
  (b(k*q+r)<a(k*q+r) <-> 0<r /\ exists i, 1<=i<=p+1 /\ q=p+3+triangle i).
Proof.
 intros Hp Hk Ha Hb q r Hr. rewrite (unique_delayed p k a Hp Hk Ha),
   (unique_delayed (p+1) k b ltac:(lia) Hk Hb). apply reversal_indices; auto.
Qed.

Definition row p k i := seq (k*(p+3+triangle i)+1) (k-1).
Definition exceptions p k := flat_map (row p k) (seq 1 (p+1)).

Lemma in_row p k i n : 0<k ->
  (In n (row p k i) <-> n/k=p+3+triangle i /\ 0<n mod k).
Proof.
 intros Hk. unfold row. rewrite in_seq. set (q:=p+3+triangle i).
 pose proof (Nat.div_mod n k ltac:(lia)) as E.
 pose proof (Nat.mod_upper_bound n k ltac:(lia)) as Hr.
 split.
 - intros [A B]. assert (D:q=n/k).
   { apply Nat.div_unique with (n-k*q); lia. }
   rewrite <- D in E. lia.
 - intros [<- H]. lia.
Qed.

Lemma row_injective p k i j n : 0<k -> In n (row p k i) -> In n (row p k j) -> i=j.
Proof.
 intros Hk H1 H2. apply in_row in H1,H2; auto. destruct H1 as [E1 _], H2 as [E2 _].
 assert (triangle i=triangle j) by lia.
 pose proof (triangle_mono_iff i j). pose proof (triangle_mono_iff j i). lia.
Qed.

Lemma rows_nodup p k l : 0<k -> NoDup l -> NoDup (flat_map (row p k) l).
Proof.
 intros Hk H. induction H as [|i l Hout Hnd IH].
 - constructor.
 - simpl. apply nodup_app_iff. split; [apply seq_NoDup|]. split; [assumption|].
   intros n H1 H2. apply in_flat_map in H2 as [j [Hj H2]].
   assert (i=j) by (eapply row_injective; eauto). subst; contradiction.
Qed.

Theorem exception_set p k n : 0<p -> 0<k ->
  (In n (exceptions p k) <-> delayed (p+1) k n < delayed p k n).
Proof.
 intros Hp Hk. pose proof (Nat.div_mod n k ltac:(lia)) as E.
 pose proof (Nat.mod_upper_bound n k ltac:(lia)) as Hr.
 pose proof (reversal_indices p k (n/k) (n mod k) Hp Hr) as R.
 rewrite <- E in R. rewrite R. unfold exceptions. rewrite in_flat_map.
 split.
 - intros [i [Hi Hrow]]. apply in_seq in Hi. apply in_row in Hrow; auto.
   destruct Hrow as [He Hpos]. split; [lia|]. exists i; lia.
 - intros [Hpos [i [Hi He]]]. exists i. split; [apply in_seq; lia|].
   apply in_row; auto.
Qed.

Theorem exception_cardinality p k : 0<k ->
  NoDup (exceptions p k) /\ length (exceptions p k) = (p+1)*(k-1).
Proof.
 intros Hk. unfold exceptions. split; [apply rows_nodup; auto using seq_NoDup|].
 assert (H:forall l, length (flat_map (row p k) l)=length l*(k-1)).
 { intro l. induction l as [|i l IH]; [reflexivity|].
   cbn [flat_map]. rewrite app_length, IH. unfold row. rewrite seq_length. cbn [length]. lia. }
 rewrite H,seq_length. reflexivity.
Qed.

End PlattOrder.
