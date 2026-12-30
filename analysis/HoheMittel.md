# Verschobene Grenze für die Zahl der erwarteten Misserfolge

**Satz.** Seien $s\le t$ die beiden Anfangsmassen, $x\ge p\ge y$ die beiden Mittel und $N\ge1$ die gesamte Zugzahl einschließlich der Anfangsentscheidung. Alle Beta-Parameter seien positiv und reell. Bezeichne mit $Q_N^i$ die größte erwartete Summe der $N$ Ergebnisse bei vorgeschriebenem ersten Zug auf Arm $i$. Der Vorteil des ersten Arms ist $D_N=Q_N^1-Q_N^2$. Schreibe $q=1-p$. Dann gilt

$$
 \boxed{(N-1)q\le 4+\lfloor q(t-s)\rfloor
          \quad\Longrightarrow\quad D_N(X(s,x),X(t,y))\ge0.} \tag{1}
$$

Bei verschiedenen Mitteln oder bei $N\ge2$ und $s<t$ ist der Vorteil strikt positiv. Hier bedeutet $X(r,z)=\mathrm{Beta}(rz,r(1-z))$. Der Beweis ist eine Erweiterung des [Vier-Misserfolge-Beweises](FourFailures.md) im Projekt von Jonathan Radeck. Er benutzt weder die offene neutrale Implikation noch die allgemeine Berry-Vermutung an anderen Horizonten.

Beispielsweise genügen bei $x=y=p=9/10$ und $t-s=50$ die Voraussetzungen für $N=91$. Die getrennten Schranken aus [FourFailures.md](FourFailures.md) und [SHIFT.md](../SHIFT.md) reichen in diesem Beispiel bis 40 bzw. 58 Züge.

## 1. Herkunft und Änderungen

Das Problem ist die [Weber-Formulierung von Berry B](https://lefttosolve.com/p/finance-berry-two-armed-bandit), siehe [Projektformulierung und Quellen](../SOURCES.md). Es geht um zwei unabhängige Beta-Prioren für Bernoulli-Arme. Die Laufscores stammen von [Liuning Peng](https://github.com/Magicalliuning/math-research-supplements/blob/f344291a51ae1d0513a7f5e04bc4ae5740848955/increments/berry/runs.md). Die gespiegelten Akten und das Zählen der Misserfolge gehen auf [Rishi Popawalas Schritte 7, 8 und 15](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/787933ceaec99e654b41e8f249cf93c6b4f5fb3b/PROOF.md) zurück. Die Idee der Verschiebung der Zugzahl mit den Anfangsmassen ist im Projekt in [SHIFT.md](../SHIFT.md) ausgeführt.

[TommyMaHaoKun, Posterior comparisons, Stand bf5dc86](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing) enthält die doppelte aktive Vergleichsbedingung und den Lean-Beweis für $(N-1)(1-x)\le3$. Der [frühere Indifferenztest](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture) nennt EugeneDraitsevs Idee der aktiven Historien.

Der Wechsel zwischen den beiden Akten, die logarithmischen Abschätzungen und die abschließende Paarung folgen [FourFailures.md, §§2 bis 8](FourFailures.md). Die Änderungen hier sind die Verschiebung nach **Misserfolgsparametern**, die Projektion unter Beibehaltung dieser Parameter in der Induktion, das Zählen bereits vorhandener Fehler beim schwereren Prior und die Anpassung des Lauftests an eine beliebige Anzahl solcher Fehler. Für **einen Zug mehr** brauchen wir die genauere Betrachtung bis zur vorletzten Beobachtung, eine diskrete Summenschranke in §7 und zweimal die Jensensche Ungleichung in §8. Damit entfällt auch die gesonderte Behandlung kleiner Prioren. Es handelt sich um einen Papierbeweis ohne Lean-Prüfung.

## 2. Die Laufscores

Halte $p$ fest, setze $e=1/q$, $E=q$, $A=X(s,p)$ und $B=X(t,p)$. Nach der Koordinatenordnung aus der Austauschgleichung genügt der Fall gleicher Mittel. Bei verschiedenen Mitteln hilft die strikte Koordinatenordnung. Für $N=1$ ist die Behauptung unmittelbar, ebenso bei gleichen Massen und Mitteln. Wir dürfen also $s<t$ und $N\ge2$ voraussetzen.

Für einen Arm $C$ bezeichne $C^+$ bzw. $C^-$ den Erfolgs- bzw. Fehlernachfolger. Mit Misserfolgsform $z$ und Masse $n$ schreibe

$$
 P_m(C)=\prod_{\ell=0}^{m-1}\left(1-\frac z{n+\ell}\right),\qquad
 \pi_C(k)=P_k(C)\frac z{n+k}.
$$

$C_r$ ist der Arm nach $r-1$ Erfolgen und einem Fehler. Wie in [FourFailures.md, §2](FourFailures.md) sind die Scores
$$
\begin{aligned}
 R_m(C,D)&=P_m(C)+\sum_{r=1}^m\pi_C(r-1)S_{m-r}(C_r,D),\\
 S_m(C,D)&=[R_m(C,D)-R_m(D,C)]_+,\\
 R_{m+1}(C,D)&=\mu C\, R_m(C^+,D)+(1-\mu C)S_m(C^-,D).
\end{aligned} \tag{2}
$$

Dabei sind $R_0=1$, $S_0=0$, und $S_m(C,D)>0$ gilt genau dann, wenn $D_m(C,D)>0$. Dies folgt aus dem dortigen Vergleich zweier Läufe bis zum jeweils ersten Misserfolg. Es wird auch die dort bewiesene Ordnung
$R_m(C^+,D)\ge R_m(C^-,D)> S_m(C^-,D)$ benutzt.

Falls das Mittel von $C$ sogar nach $m-1$ Erfolgen höchstens $\mu D$ beträgt, ist $S_m(C,D)=0$. Dafür genügt die Austauschgleichung
$$
 [D_{k+1}(C,D)]_+\le\mathbb E_C[D_k(C',D)]_+
$$
und Iteration bis zum letzten Zug. Wir verwenden diese einfache Schranke auch an späteren Stellen, wo kein bisher bewiesener Berry-Fall erforderlich ist.

## 3. Induktion mit unveränderten Fehlerparametern

Setze $a=qs$, $b=qt$, $\gamma=b-a$ und $k=\lfloor\gamma\rfloor$. Induktion über $N$ bei festem $p$ erlaubt (1) für alle kürzeren Horizonte mit ihren **eigenen** Massenabständen.

Ein Bericht $c=(i,F)$ bezeichnet $i$ Beobachtungen, davon $F$ Fehler. Er ist gut bei $qi\ge F$. Ein gutes Wort hat bei beiden Anfangsmassen ein Mittel mindestens $p$, und $\mu A^c\ge\mu B^c$. Ist es strikt gut, gilt die letzte Ungleichung strikt.

**Projektion.** Vergleiche einen guten Bericht $d=(j,f)$ auf $A$ mit einem schlechten Bericht $c=(i,F)$ auf $B$. Durch Erniedrigen der Erfolgsform des guten Arms und Erhöhen derjenigen des schlechten erhält man zwei Arme mit Mittel $p$ und Massen

$$
                         s+f/q,\qquad t+F/q .
$$

Für $f\le \gamma+F$ sind die projizierten Massen geordnet. Dann genügt zum Vergleich bei $h=N-i-j\ge1$ die Induktion, denn
$$
 q(h-1)\le4+k-qi-qj\le4+k+F-f
          =4+\lfloor\gamma+F-f\rfloor.
$$
Der gute Arm ist also vorzuziehen. Die Projektion erhält die Ganzzahligkeit des Zusatzes zur verschobenen Grenze. Eine Änderung der Mittel bei festgehaltenen Massen hätte diesen Vorteil nicht.

**Weg bis zum ersten schlechten Bericht.** Betrachte
$$
       H(c,d)=R_h(A^c,B^d)-R_h(B^c,A^d),\qquad h=N-i-j.
$$
Unterstelle $H(o,o)\le0$ für leere Berichte $o$. Der erste Fehler auf $B$ kann nach der Projektion nicht zum Sieg über $A$ führen. Daher liefert (2) bei einem ersten Erfolg $H((1,0),o)\le0$. Für gute $c,d$ gilt nach (2)

$$
 H(c,d)\ge \mu A^c H(c^+,d)
 +(1-\mu A^c)
 \big(S_{h-1}(A^{c^-},B^d)-S_{h-1}(B^{c^-},A^d)\big).
$$

Die ausgelassene Differenz ist
$(\mu A^c-\mu B^c)(R_{h-1}(B^{c^+},A^d)-S_{h-1}(B^{c^-},A^d))$,
also am gerade erreichten ersten Erfolg strikt positiv. Falls dort nur ein Zug verbleibt, ist bereits $H>0$. Andernfalls muss einer der beiden Summanden strikt negativ sein. Dasselbe gilt in jedem Folgeschritt bei $H<0$. Beim ersten Summanden füge man einen Erfolg an. Beim zweiten füge man einen Fehler an. Dann gilt $S_{h-1}(B^{c^-},A^d)>0$. Ferner ist $H(c^-,d)+H(d,c^-)<0$, direkt nach der zweiten Gleichung in (2). Nur an solchen Fehlerstellen darf man die Berichte tauschen, um mit $H<0$ weiterzugehen.

Bei fortdauernd guten Berichten ist dies unmöglich, weil $H$ bei Horizont null verschwindet. Im ersten schlechten Zustand haben wir somit

$$
 qi<F,\qquad qj\ge f,\qquad S_h(B^c,A^d)>0,\qquad h=N-i-j\ge1. \tag{3}
$$

Nach der Projektion gilt $f>\gamma+F$. Der zweite Bericht ist daher nicht leer. Sein letzter Eintrag war ein Fehler, an dem die Rollen gewechselt wurden. Damals war $B^d$ strikt bevorzugt gegenüber $A^{c_0}$ mit einem noch guten Präfix $c_0$ von $c$. Wäre $qj=f$, so hätten wir $\mu B^d=p\le\mu A^{c_0}$, $j>i$, und auch die verschobene Grenze der Induktion wäre erfüllt, da der Massenabstand gewachsen ist. Das ist unmöglich. Daher gilt $qj>f$.

Nach dem Ende von §2 erfordert (3) sogar $q(i+h-1)>F$, damit der Arm mit $F$ Fehlern nach lauter Erfolgen überhaupt $p$ übertreffen kann. Damit gilt

$$
 4+k\ge q(N-1)>f+F>\gamma+2F.
$$

Es folgen $F=1$ und $f=k+2$. Der kurze Bericht enthält also gerade einen Fehler. Vor diesem ersten Fehler kann man den kurzen Bericht noch nie verlassen haben. Damit ist $c_0=o$. Mit $u=N-j$ und $Y=B^d$ ergibt sich

$$
                S_u(Y,A)>0,\qquad q (u-1)<2. \tag{4}
$$

Nach einem weiteren Fehler auf $B^c$ bleibt das Mittel selbst nach allen danach noch möglichen Erfolgen **bis zur vorletzten Beobachtung** kleiner als $p$. Also tragen in (2) keine Fehlerterme für $R_h(B^c,A^d)$ bei. Aus (3) folgt

$$
                          P_h(B^c)>P_h(A^d). \tag{5}
$$

## 4. Das Intervall für das gegnerische Mittel

Schreibe
$$
 \alpha=1-qi>0,\quad\beta=qj-f>0,\quad
 g=f-1-\gamma\in(0,1],\quad c_*=b+f,\quad
 U=qu,\quad w=u-1,\quad L=qw=U-E .
$$
Es ist $L+\beta=q(N-1)-f\le2$. Der Arm $B^c$ hat Fehlerform $b+1$ und Masse $e(b+1-\alpha)$. Der Arm $A^d$ hat Fehlerform $a+f=b+1+g$ und Masse $e(a+f+\beta)$. Für den Quotienten der beiden Faktoren in (5) an Stelle $r$, $0\le r<h$, ist der Logarithmus höchstens

$$
 \frac{g r-e((a+f)\alpha+(b+1)\beta)}
      {(t+i+r)(s+j-a-f+r)}.
$$

Dies ist $\log z\le z-1$ für den Quotienten $z$. Die Nenner steigen, also ist der mit ihren Kehrwerten gewichtete Mittelwert der $r$ höchstens $(h-1)/2$. Die Summe der oberen Schranken muss positiv sein. Aus $q(h-1)=L-1+\alpha$ folgt

$$
 g(L-1)>(2b+2+g)\alpha+2(b+1)\beta.
$$

Insbesondere
$$
 L>1,\qquad 0<\beta<\frac{L-1}{2(b+1)},\qquad L+\beta\le2 . \tag{6}
$$

**Die verbleibende Rechnung braucht nur $e>3$.** Schreibe dazu $d=e-i>0$, $z=j-ef>0$. Aus dem strikten Vergleich vor (6), noch vor dem Einsetzen von $L$, folgt
$$
       h-1>2(fd+z)=2(j-fi),
$$
denn $g\le1$, $a+f\ge f$ und $b+1\ge1$. Rechts steht das Doppelte einer positiven ganzen Zahl. Also $h\ge4$. Wegen $N\le e(f+2)+1$ gilt gleichzeitig $h\le e+1+d-z$. Wäre $e\le3$, so ergäbe sich $(2f-1)d<e\le3$ und somit $d<1$ wegen $f\ge2$. Dann wäre $h<5$, also $h=4$ und deshalb $fd+z=1$. Es folgten $d<1/f\le1/2$, $i\le2$ und $h\le i+1+2d-z<4$, ein Widerspruch. Somit gelten $E<1/3$ und $p>2/3$.

Ab jetzt erscheint die Fehlerzahl $f$ nur noch über $c_*=b+f\ge b+2$ und die Länge $j$.

## 5. Kein Fehler in einem Lauf

Für $z>0$ sei $Z_z(v)$ der Arm mit Fehlerform $z$ und Masse $e(z+v)$ bei $v\ge0$. Wir haben $A=Z_a(0)$ und $Y=Z_{c_*}(\beta)$. Die Ableitungen aus [FourFailures.md, §5](FourFailures.md) liefern für $V=m/e$, $m\ge1$,

$$
\begin{aligned}
 -\partial_z\log P_m(Z_z(0))
   &=\sum_{\ell=0}^{m-1}
         \frac{\ell}{((e-1)z+\ell)(ez+\ell)}
      \ge\frac{V(V-E)}{2(z+V)^2},\\
 \partial_v\log P_m(Z_z(v))
   &\le\frac{ez}{p}\sum_{\ell=0}^{m-1}\frac{1}{(ez+\ell)^2}
      \le\frac{V}{p(z+V)}\left(1+\frac E z\right).
\end{aligned}
$$

Für die letzte Summe genügt $1/r^2\le(1+1/(ez))(1/r-1/(r+1))$ für $r\ge ez$. Da $a\le b$, kann man die erste Ungleichung bereits von $b$ bis $b+2$ integrieren und alle weiteren Zunahmen von $z$ ungenutzt lassen. Für **alle** $z\ge b+2$ gilt somit

$$
 \log\frac{P_m(A)}{P_m(Z_z(v))}
 \ge\frac{V(V-E)}{(b+V)(b+2+V)}
       -\frac{vV}{p(b+2+V)}\left(1+\frac E{b+2}\right). \tag{7}
$$

Wir verwenden (7) für zwei verschiedene Längen. Setze dazu
$$
 B_0(L)=\min\left(\frac{L-1}{2(b+1)},2-L\right),\qquad
 L_*=2-\frac1{2b+3}.
$$
Die beiden Schranken schneiden sich bei $L_*$. Für $d=0,1$ ist
$$
 B_0(L)\frac{b+L+E-d}{L-d}
 \ \le\
 B_0(L_*)\frac{b+L_*+E-d}{L_*-d}.
$$
Vor dem Schnitt steigt die linke Seite, weil $(L-1)/(L-d)$ und $b+L+E-d$ nicht fallen. Danach sind beide Faktoren nicht steigend, wenn man den zweiten als $1+(b+E)/(L-d)$ schreibt.

Für $d=0$ ist $B_0(L_*)/L_*\le1/(4(b+1))$, für $d=1$ ist $B_0(L_*)/(L_*-1)=1/(2(b+1))$. Ferner
$$
 \frac{b+L_*+E-d}{b+1}
 \le 1+\frac{1-d}{b+1}+\frac{2b}{3(2b+3)(b+1)}
 \le 2-d+\frac{2}{15}.
$$
Die letzte Ungleichung benutzt $(2b+3)(b+1)\ge5b$. Mit (6) und $(1+E/(b+2))/p\le7/4$ folgt
$$
 \frac{\beta(b+L+E-d)}{p(L-d)}
       \left(1+\frac E{b+2}\right)
 \le
 \begin{cases}
  14/15 & d=0,\\
  119/120 & d=1 .
 \end{cases} \tag{8}
$$

Für $m=u,v=\beta$ begrenzt (8) mit $d=0$ das Verhältnis des abgezogenen Terms zum ersten in (7). Daher
$$
                              P_u(A)>P_u(Y). \tag{9}
$$

## 6. Lage des ersten Fehlers

Betrachte im Score $R_u(Y,A)$ den ersten Fehler an Stelle $r$ mit $1\le r<u$, $m=u-r$. Mit $v_r=\beta+r/e-1$ hat $Y_r$ die Fehlerform $c_*+1$ und Masse $e(c_*+1+v_r)$. Für $v_r\le0$ ist das Mittel höchstens $p$. Daher ist $S_m(Y_r,A)=0$ durch die Induktion, denn $Y_r$ hat gegenüber $A$ größeren Massenabstand als das ursprüngliche Paar.

Bei $v_r>0$ könnte ein weiterer Fehler auf $Y_r$ mit den verbleibenden Beobachtungen höchstens bis zum Mittel $p$ vor der letzten Entscheidung zurückführen, da $\beta+L\le2$. Nach §2 und (2) gilt
$$
             S_m(Y_r,A)\le[P_m(Y_r)-P_m(A)]_+ . \tag{10}
$$
Für $r\le e$ und $v_r>0$ sind $0<v_r\le\beta$, $V=m/e\ge L+E-1$ und $V-E>0$. Da $(b+V)/(V-E)$ mit $V$ fällt, begrenzt (8) mit $d=1$ das Verhältnis des abgezogenen Terms zum ersten in (7), angewandt auf $z=c_*+1$ und $v=v_r$. Damit kann ein Fehler nur bei $e<r<u$ zum Score $R_u(Y,A)$ beitragen.

Bei $e<r<u$ hat $A_r$ Mittel mindestens $p$. Nach einem Fehler auf $Y$ würden alle möglichen weiteren Erfolge vor der letzten Entscheidung der $m=u-r$ Züge höchstens zum Mittel $p$ führen, denn $\beta+(m-1)/e=\beta+L-r/e<1$. Daher $R_m(Y,A_r)=P_m(Y)$ und $S_m(A_r,Y)\ge[P_m(A_r)-P_m(Y)]_+$.

Wie in [FourFailures.md, §8](FourFailures.md) sei $\rho_X=P_{u-1}(X)-P_u(X)$. Für $k'=r-1$ ist wegen der gleichen Wahrscheinlichkeit aller Wörter mit einem Fehler und (10)
$$
\begin{aligned}
 \pi_A(k') S_m(A_r,Y)&\ge [\rho_A-\pi_A(k')P_m(Y)]_+,\\
 \pi_Y(k') S_m(Y_r,A)&\le [\rho_Y-\pi_Y(k')P_m(A)]_+ .
\end{aligned} \tag{11}
$$
Zwei Vergleiche reichen zum Abschluss.

## 7. Erster Vergleich

Es gilt $\pi_Y(k')P_m(A)\ge\pi_A(k')P_m(Y)$. Setze $\lambda=c_*-a\ge2$, $e'=e(1+\beta/\lambda)$ und $K=ae\beta/\lambda<e/4$ nach (6). Betrachte den Arm $T_z$ mit Fehlerform $z$ und Masse $n_z=e'z-K$, $a\le z\le c_*$. Die Enden sind genau $A,Y$. Wegen $r>e$ und $u<2e+1$ ist $k'\ge m-1$ und $k'>K$. Differenzieren ergibt
$$
 \frac{d}{dz}\log\frac{\pi_{T_z}(k')}{P_m(T_z)}
 =\frac{k'-K}{z(n_z+k')}
   -\sum_{\ell=m}^{k'-1}
          \frac{\ell-K}{(n_z-z+\ell)(n_z+\ell)} .
$$
Ist $k'=m-1$, wird anstelle der negativen Summe der positive Term für $\ell=k'$ addiert. Sonst setze $n=e'z$, $p'=1-1/e'$ und $M=k'-K$. Lasse nichtpositive Summanden aus und benutze für $v=\ell-K>0$ die Schranke
$$
 \frac{v}{(p'n+v)(n+v)}
 \le\frac1{p'}\frac{v}{(n+v)^2}
 \le\frac1{p'}\left(G(v+1)-G(v)\right),\qquad
 G(v)=\frac{v(v-1+K)}{2n(n+v)} .
$$
Für die zweite Ungleichung ist nach Multiplikation mit $2n(n+v)^2(n+v+1)$ zu prüfen, dass
$$
 v\{(v-1)n+v(v+1)\}+Kn(n+v)\ge0.
$$
Dies folgt aus $v-1\ge-K$ wegen $\ell\ge1$. Auch $G(v)\ge0$. Die Summe ist somit höchstens $M(k'-1)/(2p'n(n+M))$. Weil $k'-1\le u-3<2(e-1)\le2(e'-1)$, ist die Ableitung nichtnegativ. Integrieren über den ganzen Abschnitt bis $c_*$ beweist den Vergleich.

## 8. Zweiter Vergleich

Es gibt $C=u-\lfloor e\rfloor-1\ge1$ ganze $r$ mit $e<r<u$. Zu zeigen ist
$$
           F(A)>F(Y),\qquad F(X)=P_u(X)+C\rho_X.
$$
Setze $J=C-1\in[0,w-e]$. Für einen Arm mit Masse $n$ und Fehlerform $z$ ist $F(X)=P_w(X)(1+Jz/(n+w))$.

### 8.1. Untere Schranke für die Ableitung

Schreibe $M=(2L-E)/3$ in diesem Abschnitt. Auf $Z_z(0)$ ist
$$
 -\frac{d}{dz}\log F
 =\sum_{\ell=1}^{w-1}\frac{\ell}{((e-1)z+\ell)(ez+\ell)}
      -\frac{Jw}{(ez+w)(ez+w+Jz)}
 \ \ge\ D(z)
$$
mit
$$
 D(z)=\frac{L(L-E)}{2(pz+M)(z+M)}-\frac{L-1}{(z+1)(z+L)} . \tag{12}
$$
In der Summe verwenden wir Jensen mit Gewichten proportional zu $\ell$ für die konvexe Funktion $\ell\mapsto1/(((e-1)z+\ell)(ez+\ell))$. Ihr gewichtetes Argument ist $(2w-1)/3=eM$. Den abgezogenen Term schätzen wir durch Einsetzen von $J=w-e$ nach oben ab.

### 8.2. Positivität und Konvexität

Wir zeigen $D>0$ und $D''\ge0$. Es gilt $M\le4/3$, $M\le pL$ und
$$
 \frac{L(L-E)}{L-1}
 =1+p+(L-1)+\frac p{L-1}
 \ge (1+\sqrt p)^2
 \ge 4-2E-E^2/3\ge 89/27 .
$$
Hier ist $(1-\sqrt p)^2=E^2/(1+\sqrt p)^2\le E^2/3$.

Schreibe $f(z)=1/((pz+M)(z+M))$, $g(z)=1/((z+1)(z+L))$. Die zweite Ableitung von $f$ ist $2f$ mal
$$
 \frac1{(z+M)^2}+\frac1{(z+M)(z+M/p)}+\frac1{(z+M/p)^2}
$$
und analog für $g$ mit $1,L$ anstelle von $M,M/p$. Jeder der zwei Quotienten $g/f$, $g''/f''$ ist daher höchstens
$$
 \frac{pz+M}{z+L}
 \left(\frac{z+M}{z+1}\right)
 \max\left(1,\frac{z+M}{z+1}\right)^2 .
$$
Mit $r=1/(z+1)$ und $M/L\le2/3$ ist der erste Faktor höchstens
$p-(p-M/L)r\le1-r/3$. Die anderen Faktoren sind zusammen höchstens $(1+r/3)^3$. Das Produkt der Schranken steigt als Funktion von $r\in[0,1]$ bis $128/81$. Das ist kleiner als $89/54$, also gelten beide Behauptungen.

### 8.3. Mitte des Integrationsabschnitts

Für $z\ge1$ gilt
$$
 \frac{(pz+M)(z+M)}{(z+1)(z+L)}\le1-\frac89E. \tag{13}
$$
Die Differenz nach Multiplikation mit dem Nenner hat quadratischen Koeffizienten $E/9$. Der lineare Koeffizient ist fallend in $L$, der konstante ist konkav in $L$. Für beide ist das Minimum bei $L=2$. Dort betragen sie $(1-2E-E^2)/3>0$ und $(2-8E-E^2)/9$. Die Summe der drei unteren Schranken ist $(5-13E-4E^2)/9>0$.

Mit (12), (13) und §8.2 folgt
$$
 \frac{2D(z)(z+1)(z+L)}{L-1}
 \ge \frac{4-2E-E^2/3}{1-8E/9}-2
 >\frac{3(1+E/2)}{2p}.
$$
Für den letzten Schritt multipliziere die Differenz mit $p(1-8E/9)$. Es bleibt mindestens $1/2-59E/36+5E^2/9$, auf $[0,1/3]$ fallend und positiv. Weil $(z+1)(z+L)/(z(z+L+1))=1+L/(z(z+L+1))\le3/2$, ergibt sich
$$
             2D(z)>\frac{L(L-1)}{2p z(z+1+L)}
                             \left(1+\frac E{z+1}\right). \tag{14}
$$

### 8.4. Integration

Auf $[a,c_*]$ genügt nach der Positivität von $D$ das Integrieren über $[b,b+2]$. Wegen der Konvexität von $D$ ergibt Jensen mindestens $2D(b+1)$. Am Ende muss man noch die Masse bei Fehlerform $c_*$ von $ec_*$ nach $e(c_*+\beta)$ anheben. Dabei sinkt der zweite Faktor in $F$. Daher genügt als obere Schranke für die Zunahme von $\log F$ die aus §5 für $\log P_w$,
$$
      \frac{\beta L}{p(b+2+L)}\left(1+\frac E{b+2}\right)
 \le \frac{L(L-1)}{2p(b+1)(b+2+L)}\left(1+\frac E{b+2}\right).
$$
Nach (14) bei $z=b+1$ ist das strikt weniger als $2D(b+1)$. Damit folgt $F(A)>F(Y)$.

## 9. Abschluss

Wegen des ersten Vergleichs beträgt der mögliche Nachteil des ersten Arms in (11) pro Fehlerposition höchstens $[\rho_Y-\rho_A]_+$. Nach dem zweiten Vergleich und (9) gilt insgesamt
$$
 R_u(A,Y)-R_u(Y,A)
 \ge P_u(A)-P_u(Y)-C[\rho_Y-\rho_A]_+\ge0 .
$$
Wieder ist dies ein Widerspruch zu (4). Das schließt die Induktion und beweist (1). $\square$

## 10. Prüfung

**python -B hoch.py** prüft die Verschiebung und Zählung in 20017 ganzzahligen Kombinationen mit rationalen Grenzwerten. Weitere 714 rationale Kostenvergleiche enthalten 3640 gemischte Produkte aus §7. Bei 18, 21 und 22 Zügen werden je ein konkretes Beispiel mit verschiedenen Anfangsmassen und gleichem Mittel vollständig über die Laufscores und die Austauschgleichung berechnet. Die angezeigten Dezimalwerte sind gerundet. Die Prüfungen selbst verwenden Brüche.

**python -B jensen.py** prüft die Positivität von $D$, dessen Konvexität und die Schranke (14) nochmals unabhängig als Polynomungleichungen. Dafür setzt es $L=(1+2u)/(1+u)$, $E=l/(3(1+l))$ für nichtnegative $u,l$ ein, beseitigt die positiven Nenner und prüft sämtliche Koeffizienten in $u,l,z$ bzw. $u,l,b$ auf Nichtnegativität. Jeder konstante Koeffizient ist strikt positiv. Der Papierbeweis braucht diese Rechnungen nicht.
