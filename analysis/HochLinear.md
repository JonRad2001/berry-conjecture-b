# Die lineare Schranke bis zum oberen Mittelrand

Für Jonathan Radeck durch OpenAI Codex am 30.12.2026. **Papierbeweis.** Keine Prüfung der asymptotischen Abschätzungen in Lean. Das allgemeine Problem ohne Größenbedingung bleibt offen.

## 1. Aussage und Quellen

Es gibt eine absolute Konstante $C$ mit folgender Eigenschaft. Zwei unabhängige Bernoulli-Arme haben positive reelle Beta-Prioren mit Massen $s\le t$ und Mitteln $p_1\ge p_2$. Für die zugehörige Lücke $G_n$ bei insgesamt $n+1$ Zügen gilt

$$
             p_1\ge 1/2,\quad t\ge C n
                 \quad\Longrightarrow\quad G_n\ge0.                 \tag{1}
$$

Für $s<t$ und $n\ge1$ ist die Ungleichung strikt. Allgemeiner gibt es zu jeder festen Zahl $\kappa>0$ eine Konstante $C_\kappa$ für dieselbe Aussage bei $p_1\ge\kappa$. Die Konstante wird hier nicht numerisch bestimmt.

Die Grundlagen sind Donald A. Berrys Austausch und Ordnung, Liuning Pengs Laufrekursion sowie [FourFailures](FourFailures.md) mit den dort genannten Quellen, [SHIFT](../SHIFT.md), Rishi Popawalas [homogener Vergleich](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/aa2359eb77098d6e927df427e6f201503f664d49/PROOF.md) und die Beiträge zu [Linear](Linear.md). Von Linear werden insbesondere die analytische Wärmegleichung mit der Grenzkorrektur aus [Konvergenz](Konvergenz.md) und die getrennte Mittelung aus [Linear §§5 bis 7](Linear.md) gebraucht. Die beiden neuen Hilfsbeweise stehen in [HochLeiter](HochLeiter.md) zur stationären Lösung für geometrische Wartezeiten und [HochWege](HochWege.md) zur Zählung der Ränder an vorgegebenen Beobachtungszeiten.

Die Mittelordnung und Linear erledigen alle Fälle außer gemeinsamen hohen Mitteln. Es genügt, $p_1=p_2=p_0\ge7/8$ anzunehmen. Bei der allgemeineren Aussage und $p_1<7/8$ benutzt man Linear mit $\min(\kappa,1/8)$, indem man zuerst beide Mittel auf $p_1$ setzt. Bei $n=0$ genügt die Mittelordnung, bei $t-s\ge n$ der verschobene Horizont. Es bleibt $0\le\tau=t-s\le n$. Setze $L=t$, $u=(n+1)/L$ und $q_0=1-p_0$. Es genügt eine hinreichend kleine feste obere Schranke für $u$.

### 1.1 Rekursion mit Läufen

Im Beweis bezeichnet $h$ die gesamte verbleibende Zugzahl. Für einen Arm $C$ sei $P_l(C)$ die Wahrscheinlichkeit der ersten $l$ Erfolge in Folge, $C^{[l]}$ der entsprechende Posterior und $C_l$ der Posterior nach $l-1$ Erfolgen und einem Misserfolg. Die Länge $T$ eines Laufs bis einschließlich des ersten Misserfolgs hat Massen $\pi_C(l)=P_{l-1}(C)-P_l(C)$. Ein Arm mit Masse $S$ und Misserfolgswahrscheinlichkeit $q_C$ erfüllt

$$
     P_l(C)=\prod_{\nu=0}^{l-1}\left(1-\frac{S q_C}{S+\nu}\right).
$$

Schreibe $g_h$ für den Vorteil des zunächst vorgeschriebenen ersten gegenüber dem zunächst vorgeschriebenen zweiten **Lauf**, jeweils bis zum ersten Misserfolg oder bis zum Ende und mit optimaler Fortsetzung. Nach der Laufrekursion in FourFailures §2 gilt $g_0=0$ und

$$
 g_h(A,B)=P_h(A)-P_h(B)
    +\sum_{l=1}^h\pi_A(l)[g_{h-l}(A_l,B)]^+
    +\sum_{l=1}^h\pi_B(l)[g_{h-l}(A,B_l)]^- .                       \tag{2}
$$

Die Vorzeichenteile sind $[z]^+=\max(z,0)$ und $[z]^-=\min(z,0)$. Insbesondere ist $|g_h|\le1$. Für $h\ge1$ hat $g_h$ genau das Vorzeichen von $G_{h-1}$. Die Gründe sind der Vergleich zweier in umgekehrter Reihenfolge vorgeschriebener Läufe bis zu beiden Misserfolgen und die Tatsache, dass ein optimaler Arm nach einem Erfolg optimal bleibt. Auch die Koordinatenordnung der Laufwerte folgt in FourFailures §2. Für den Übertrag in den folgenden Vergleichen genügt die Vorzeichenordnung der normalen Lücke.

Der Fall $(n+1)q_0\le1$ ist bereits durch FourFailures abgedeckt. Direkt sind nach einem Misserfolg selbst bei ausschließlich weiteren Erfolgen die Mittel des betreffenden Arms höchstens $p_0$. Sein positiver Vorteil gegen den unberührten anderen verschwindet daher nach der Schranke aus FourFailures §2. In (2) bleiben nur die ersten beiden Terme, deren Differenz bei $s<t$ und $n\ge1$ positiv ist. Wir nehmen im Folgenden $(n+1)q_0>1$ an.

## 2. Zustände und Entscheidungsgrenze

Nach $i,j$ bisherigen Beobachtungen lauten die Massen $S=s+i,\ T=t+j$, die Restzeit $h=n+1-i-j$. Bei einem Arm als Index bezeichnet $T$ in einer Erwartung weiter die Laufzeit, sonst die zweite Masse. Mit $q_A=1-p_A$ und $q_B=1-p_B$ betrachten wir die Zustände

$$
 \begin{aligned}
     S q_A&\ge s q_0,& q_A&\le q_0+2(i+j)/L,\\
     T q_B&\ge s q_0/2,& q_B&\le q_0+2(i+j)/L+C_0\sqrt{n+1}/L .
 \end{aligned}                                                       \tag{3}
$$

Alle tatsächlichen Übergänge bleiben innerhalb des Bereichs der nächsten Stufe, da die Misserfolgsformen nicht abnehmen und sich Mittel pro Schritt höchstens um $2/L$ ändern. Für kleines $u$ sind beide $q_A,q_B$ höchstens $1/4$. Außerdem gilt $q_A L\ge c/u$ und entsprechend $q_B L\ge c/u$.

Setze $x=S/L,\ y=T/L$ und benutze das analytische $B=(y-x)b(x,y,w)$ aus Konvergenz. Die lokale Lage ist

$$
       Z^{\rm loc}=\frac{L(p_A-p_B)}{\sqrt{p_A}}
          +\sqrt{1+q_A h}\,B(x,y,(h+1/q_A)/L).
$$

Wir beweisen bei jedem $h\ge1$ für eine kleine feste Zahl $\rho>0$

$$
             |Z^{\rm loc}|\ge 2\rho
                 \quad\Longrightarrow\quad
                    \operatorname{sgn} g_h=\operatorname{sgn}Z^{\rm loc}.
                                                                         \tag{4}
$$

Nach der Mittelordnung genügt der Test bei $Z^{\rm loc}=\pm2\rho$ und festem $p_A$. Beide zugehörigen Werte für $q_B$ liegen in (3) für genügend großes festes $C_0$ und kleines $u$. In der Tat weichen sie von $q_A$ höchstens um $C(1+u\sqrt{1+q_A h})/L$ ab. Relativ zu $q_A$ ist dies $O(u)$ wegen $q_A L\ge c/u$ und $h\le uL$. Auch die Massen unterscheiden sich nur um einen relativen Betrag $O(u)$.

### 2.1 Die festen Einheiten eines Vergleichs

Beginne in einem dieser beiden Testzustände mit Restzeit $N$. Halte von dort aus $q=q_{A,\rm Start},\ p=1-q,\ P=\sqrt p$ fest und setze

$$
       A_*=qL,\quad M=qN,\quad U=L(p_A-p)/P,\quad V=L(p_B-p)/P,
          \qquad R=U-V,\quad D_h=A_* g_h/P .
$$

Die Laufrekursion für $D$ hat also Anfangsterm $\mathcal P_h=A_*(P_h(A)-P_h(B))/P$. Auf dem ab diesem Start erreichten Gitter werden jetzt die neuen Zeiten $i,j$ ab null gezählt, $h=N-i-j$. Die Massen und $x,y$ werden weiterhin mit ihren tatsächlichen Werten verwendet. Setze

$$
 H=1+qh,\quad w=H/A_*,\quad r_A=\sqrt{\frac{p_A q_A}{p q}},\qquad
             Z=R+r_A\sqrt H B(x,y,w).
$$

Es gilt $M+1\le C u A_*$. Die Lage $Z$ erfüllt am Vergleichsstart genau $Z=Z^{\rm loc}$. Die folgenden Rechnungen werden bis zur ersten Überschreitung der Schranke $\eta A_*$ für die gesamte Zahl der neuen Misserfolge ausgeführt, mit fester kleiner Konstante $\eta>0$. Bis dahin, einschließlich eines zusätzlichen Laufs, bleiben beide Misserfolgswahrscheinlichkeiten bei $q(1+O(\eta+u))$, wegen (3), der Startbedingung und der Posteriorformel. Man kann hierfür $u$ nach der Wahl von $\eta$ beliebig klein machen.

Auf diesem Gebiet ist

$$
             Z=\sqrt{p_A/p}\, Z^{\rm loc}+O(u).
$$

Denn in der zweiten Korrektur stehen nach gemeinsamer Normierung unter der Wurzel die beiden Größen $q_A h+q_A/q$ und $q_A h+1$. Ihr Unterschied ist beschränkt. Die Parameter $w$ unterscheiden sich um höchstens $C/A_*$ und $H/A_*\le Cu$. Die Schranke folgt mit $B=O(u)$ und den beschränkten Parameterableitungen. Somit liefert die Induktionsannahme bei kleineren positiven Restzeiten die benötigten Vorzeichen schon für $|Z|\ge C_1\rho$ mit festem $C_1$.

Die Verschiebung $c=r_A\sqrt H B$ erfüllt HochWege (1), (2) mit einem festen Vielfachen von $u$. In der Tat sind die Ableitungen von $r_A$ in $U$ von Größe $O(1/A_*)$. Pro Erfolg kostet seine Änderung $O(q/A_*)$, pro Misserfolg $O(1/A_*)$. Der Faktor $\sqrt H B$ ändert sich pro Beobachtung höchstens um $Cuq/\sqrt H$. Die Schranken in HochWege gelten damit für den tatsächlichen Vergleich. Bei der ersten Überschreitung der Misserfolgsschranke kosten alle dort benötigten gewöhnlichen Werte und Testwerte zusammen höchstens $C_\eta A_*^3 e^{-c_\eta A_*}$ in Erwartung. Die Lücke ist auf $C A_*$ beschränkt, die später definierten Testwerte ebenfalls wegen $|U|+|V|\le C A_*$ am ersten Austritt. Die Zahl der möglichen ersten Austritte auf dem Laufgitter ist höchstens $C(1+A_*)^2$ und die Wahrscheinlichkeit einer Überschreitung folgt aus HochWege §4.1. Die Schranke wird nur bei genügend großem $M$ verwendet.

## 3. Einzelne Läufe und der kurze Vergleich

Schreibe $l$ für die Länge eines Laufs, $v_l=ql$. Für den jeweiligen Arm $C$ mit aktueller Masse $S_C$ und Misserfolgswahrscheinlichkeit $q_C$ ist die Änderung seiner Höhe nach diesem Lauf

$$
             \Delta U_C=\frac L{S_C+l}\frac{l q_C-1}P .              \tag{5}
$$

Bei einem Lauf des zweiten Arms wird dieser Zuwachs in $R$ mit negativem Vorzeichen benutzt. Unter der Beschränkung in §2.1 gelten für $l\le h$ die Schranken

$$
 P_l(C)\le C e^{-c v_l},\quad
 \pi_C(l)\le C q e^{-c v_l},\quad
 |\Delta U_C|\le C(1+v_l).
$$

Sie folgen direkt aus den Produkten, weil die beteiligten Misserfolgswahrscheinlichkeiten mit $q$ vergleichbar sind. Für den Vergleich mit der eingefrorenen geometrischen Wartezeit von HochLeiter setze

$$
      \varepsilon=\frac{1+|U|+|V|}{A_*},\qquad
      \zeta_l=(v_l-1)/P,\qquad \alpha_C=L/(S_C+1).
$$

Wegen $|q_C/q-1|\le C\varepsilon$ und $l/L=v_l/A_*$ folgt

$$
 \begin{aligned}
   |\pi_C(l)-qp^{l-1}|&\le C q e^{-c v_l}(1+v_l)^2\varepsilon,\\
   |\Delta U_C-\alpha_C\zeta_l|&\le C(1+v_l)^2\varepsilon,\\
   |\Delta c|&\le Cu(1+v_l)/\sqrt H .
 \end{aligned}                                                       \tag{6}
$$

Für die erste Zeile teleskopiert man die Produkte. Jeder ausgetauschte Erfolgsfaktor kostet höchstens $C q(1+v_l)\varepsilon$, und die übrigen Faktoren liefern die Exponentialschranke. Die letzte Zeile folgt aus HochWege (2) mit genau einem Misserfolg und $H/A_*\le Cu$. Weiter gilt

$$
       |\mathcal P_h|\le C (1+H)^2 e^{-cH}(1+|R|).                    \tag{7}
$$

Zum Beweis sind die Erfolgswahrscheinlichkeiten der beiden Arme nach $\nu$ Erfolgen höchstens um $C(|R|+q\nu)/L$ verschieden. Teleskopieren der Produkte liefert (7).

### 3.1 Momente eines vollständigen Laufs

Für die folgenden Momentenformeln lasse den Lauf $T_C$ bis zum ersten Misserfolg laufen, auch wenn dieser erst nach Ende der betrachteten Zeit eintritt. Für jede feste benötigte Potenz $d$ ist $\mathbb E(q T_C)^d\le C_d$. Bedingt auf die verborgene Misserfolgswahrscheinlichkeit $\theta$ sind die Momente durch $C_d\theta^{-d}$ beschränkt, und für ganzzahliges $d$ gilt

$$
             \mathbb E\theta^{-d}
                  =\prod_{l=1}^d\frac{S_C-l}{S_C q_C-l}\le C_d q^{-d}.
$$

Hier wird nur $S_C q_C\ge c A_*$ hinreichend groß benötigt. Insbesondere kostet die Einschränkung von Momenten auf $qT_C\le H/2$ bzw. auf $T_C\le h$ höchstens $C_d e^{-cH}$ durch Cauchy-Schwarz und die produktförmige Schwanzwahrscheinlichkeit bis zur entsprechenden Zeit.

Der Zuwachs in (5) hat Mittel null über einen vollständigen Lauf, und es gilt

$$
 \mathbb E(\Delta U_C)^2=
       \mathbb E(q T_C)\left(\frac L{S_C}\right)^2
                  \frac{p_C q_C}{p q}+O(1/A_*) .                     \tag{8}
$$

Dies folgt aus der Martingaleigenschaft der Höhe, für die erste Aussage auch durch beschränktes Stoppen und Grenzübergang. Das zweite Moment ist die Summe der erwarteten bedingten Schrittvarianzen bis zum Stopp. Beim $l$-ten erreichten Schritt beträgt die Varianz genau
$[L/(S_C+l)]^2 q_{C,l-1}(1-q_{C,l-1})/p$ mit $q_{C,l-1}=S_C q_C/(S_C+l-1)$. Gegenüber $(L/S_C)^2 q_C p_C/p$ beträgt der Fehler höchstens $C q l/L$ auch bei großen $l$. Die erwartete Summe ist daher $O(1/A_*)$ durch das zweite Moment der Laufzeit.

### 3.2 Beschränkte effektive Zeit

Für jedes feste $K$ gilt (4) unmittelbar bei $M\le2K$ und hinreichend kleinem $u$ in Abhängigkeit von $K,\rho$. Hierbei muss auch $M$ nahe null zugelassen werden.

Benutze das homogene Vergleichsproblem $d_0(z)=0$ und

$$
 d_h(z)=qh p^{h-1}z+
       \sum_{l=1}^h q p^{l-1}
         \big([d_{h-l}(z+\zeta_l)]^+
                   +[d_{h-l}(z-\zeta_l)]^-\big).
$$

Die Funktionen sind ungerade und streng wachsend für $h\ge1$, mit Steigung mindestens $qh p^{h-1}\ge c_K qh$ durch den ersten Summanden. Die Lipschitzkonstante ist höchstens $C_K qh$. Zur oberen Schranke rolle die Differenz zweier Anfangshöhen mittels Sekantensteigungen wie in Hilfssätze §2 aus. Der Maximalbeitrag pro Punkt ist höchstens $qh$ mal die Höhendifferenz, jedes Gewicht ist höchstens eins und die erwartete Zahl der Laufgitterpunkte höchstens $(1+qh)^2$. Denn sie wird durch das Produkt der um eins vergrößerten Misserfolgszahlen auf den beiden unabhängigen Stapeln bis zur Länge $h$ beschränkt. Es folgt auch $|d_h(z)|\le C_K qh |z|$.

Vergleiche $D_h$ auf dem echten Laufgitter mit $d_h(R)$. Hier ist keine Beschränkung der Misserfolgszahlen nötig. Sei $f$ die bisherige Gesamtzahl der neuen Misserfolge. Dann gilt am aktuellen Punkt

$$
       |R|+|U|+|V|\le C_K(1+f),\qquad
       |q_C/q-1|\le C_K(1+f)/A_*\le C_K u(1+f).
$$

Dies folgt aus den Präfixformeln von HochWege und der Startbedingung. Für $l\le h$ sind damit die Abweichungen $\Delta U_C-\zeta_l$ höchstens $C_K u(1+f)$ und die der Wahrscheinlichkeiten $\pi_C(l)-qp^{l-1}$ höchstens $C_K q u(1+f)$ im Betrag. Zur letzten Behauptung verwende die Abweichung des letzten Misserfolgsfaktors direkt und beim Teleskopieren der übrigen Faktoren den festen homogenen Endfaktor $q$. Da $ql\le2K$, genügt die angegebene Schranke.

Für den Anfangsterm in (2) gilt

$$
             |\mathcal P_h-qh p^{h-1}R|
                          \le C_K qh\,u(1+f)^2 .
$$

Nach $\nu<h$ Erfolgen ist nämlich der Unterschied der beiden Erfolgswahrscheinlichkeiten

$$
      (p_A-p_B)\left(1-\frac{\nu}{S+\nu}\right)
                 +q_B\frac{\nu(T-S)}{(S+\nu)(T+\nu)}.
$$

Die Abweichung vom Anfangsunterschied ist höchstens $C_K u(1+f)/L$ wegen $|T-S|\le C u L$. Beim Teleskopieren der Produkte weichen die übrigen Faktoren als Produkt höchstens um $C_K u(1+f)$ von $p^{h-1}$ ab. Dies gibt die Behauptung nach Multiplikation mit $A_*/P$.

Zusammen mit der Lipschitzschranke für $d_h$ kostet der gesamte Fehler eines Rekursionsschritts höchstens $C_K qh\,u(1+f)^3$. Die Gesamtzahl der Misserfolge auf beiden echten Stapeln bis zur Länge $N$ hat alle festen benötigten Momente beschränkt durch Konstanten in Abhängigkeit von $K$. Für einen Stapel mit Anfangsform $S_C q_C$ ist das $d$-te fallende faktorielle Moment höchstens $N^d\prod_{l=0}^{d-1}(S_C q_C+l)/(S_C+l)$ durch die Beta-Mischung. Dies ist hier beschränkt, da $Nq\le2K$, $q_C/q$ am Start beschränkt und $S_C q_C\ge c/u$ ist. Wie oben ist die Zahl der Gitterpunkte durch ein Quadrat in dieser Gesamtzahl beschränkt. Ausrollen mit Gewichten höchstens eins ergibt

$$
                  |D_N-d_N(R_{\rm Start})|\le C_K qN u.
$$

Am Teststart ist $R_{\rm Start}=Z^{\rm loc}+O_K(u)$. Die untere Steigungsschranke für $d_N$ beweist (4) bei $M\le2K$, ohne Teilung durch eine nicht gleichmäßig große Wahrscheinlichkeit.

## 4. Die angepasste Vergleichsfunktion

### 4.1 Der Wert bei fester Wahl nach dem ersten Lauf

Für ein Vorzeichen $\epsilon=+$ sei der aktive Arm der erste und der passive Arm der zweite. Bei $\epsilon=-$ sind die Rollen vertauscht. Verwende $\epsilon$ bei Multiplikation als $1$ bzw. $-1$. Sei $C$ der passive Arm. Definiere an jedem Punkt

$$
 \begin{aligned}
    a_h^\epsilon&=q\sum_{l=0}^{h-1}P_l(C),\\
    b_h^\epsilon&=\frac{qL}{P}\sum_{l=0}^{h-1}
                           P_l(C)\big(p_{C^{[l]}}-p_C\big),\\
    F_h^\epsilon&=a_h^\epsilon R-\epsilon b_h^\epsilon .
 \end{aligned}                                                       \tag{9}
$$

Beide Summen verschwinden bei $h=0$. Diese Funktion erfüllt bei festem Vorzeichen an Eltern und Kindern die exakte affine Laufgleichung

$$
                   F_h^\epsilon=\mathcal P_h+
                    \mathbb E_e\big[
                     F_{h-T_e}^{\epsilon\,\prime}\mathbf1_{\{T_e\le h\}}\big],
                                                                        \tag{10}
$$

wobei $e$ den aktiven Arm bezeichnet. Für $\epsilon=+$ ist $P F_h^+/A_*$ die Differenz zwischen ständiger Wahl des ersten Arms und der Vorgabe eines zweiten Laufs mit anschließender ständiger Wahl des ersten. In der Tat entstehen vor Ende des zweiten Laufs genau die summierten Unterschiede der prädiktiven Mittel. Die Zerlegung, in der zunächst je ein Lauf auf beiden Armen in den beiden Reihenfolgen vorgeschrieben wird, liefert (10). Danach wird immer der erste Arm gewählt. Für $\epsilon=-$ spiegele die Rollen und das Vorzeichen. Dies zeigt (10) einschließlich des Falls, dass der zweite vorgeschriebene Lauf nicht mehr vor Ende beginnt.

Im Bereich von §2.1 gilt gleichmäßig bei $h\ge1$

$$
 \begin{aligned}
     c\min(1,qh)&\le a_h^\epsilon\le C\min(1,qh),&
            0&\le b_h^\epsilon\le C a_h^\epsilon,\\
    |a_h^\epsilon-1|&\le C(\varepsilon+e^{-cH}),&
    |b_h^\epsilon/a_h^\epsilon-P|&\le C(u+\varepsilon+e^{-cH}).
 \end{aligned}                                                       \tag{11}
$$

Die erste Zeile folgt aus den Produkten bis zum Ende und
$p_{C^{[l]}}-p_C=q_C l/(S_C+l)$. Bei der zweiten Zeile reicht für $H\ge2$ der Vergleich mit den unendlichen Summen

$$
    a_\infty^\epsilon=q\frac{S_C-1}{S_C q_C-1},\qquad
    b_\infty^\epsilon=\frac{qL}{P}\frac{p_C}{S_C q_C-1}.
$$

Die erste Formel ist das Mittel der geometrischen Wartezeit unter der Beta-Mischung. Für die zweite summiere $P_l(C) p_{C^{[l]}}=P_{l+1}(C)$. Die Reste der beiden Summen sind höchstens $C e^{-cH}$ durch die Momentenschranken von §3.1 und Cauchy-Schwarz, bei $b_h^\epsilon$ mit der Schranke $q_C l/S_C$ auf die Mitteländerung. Bei einem Zug des aktiven Arms bleiben die unendlichen Summen mit festgehaltenem Vorzeichen unverändert.

### 4.2 Stationäre und zeitabhängige Anteile

Benutze HochLeiter mit dem festen $q$ ab dem Vergleichsstart und den jeweiligen Faktoren $\alpha=L/(S+1)$ und $\beta=L/(T+1)$ am aktuellen Punkt. Es seien $Q=Q_{\alpha,\beta}$, $m_+=\beta/\alpha,\ m_-=\alpha/\beta$, $\mathcal K(z)=Q(z)-m_{\operatorname{sgn}z}z$ und $d_\pm$ die Konstanten aus HochLeiter (6) bzw. Linear (20). Setze $d_0=d_+(1,1)$, $J=qh+H_0$ mit $H_0$ hinreichend groß und fest,

$$
      E_J(z)=2\int_{|z|/\sqrt J}^\infty
                      \frac{e^{-t^2/2}}{\sqrt{2\pi}}\,dt,\qquad
      \lambda_J=\sqrt{2/\pi}/\sqrt J,\quad
      b_J^*=\frac{1-P\lambda_J}{1+d_0\lambda_J},\qquad
      C_*=(y/x)(1+P_+'(0)),\quad \Lambda=C_* b_J^* .
$$

Die gemischte Schreibweise $P_\pm(v)$ bezeichnet im Folgenden ausschließlich die analytischen Funktionen aus Konvergenz mit den Parametern $(x,y,w)$ aus §2.1, $P_l(C)$ dagegen weiterhin die Wahrscheinlichkeit einer Erfolgsfolge. Die Werte $d_\pm$ sind beschränkt und Lipschitz in den Parametern, mit $d_\pm=\pm d_0+O(u)$. Wie in Linear §5.1 ist $d_0=-\mathbb E\zeta^3/3=-(1+p)/(3P)$ durch die Wiener-Hopf-Identität auf den Polynomen zweiten und dritten Grades. Das dritte Moment ergibt sich direkt aus der geometrischen Verteilung. $C_*$ ist $1+O(u)$ und ändert sich bei einem Lauf der Länge $l$ höchstens um $C v_l/A_*$. $E_J$ erfüllt die Wärmegleichung mit den Ableitungsschranken aus Linear §5.2.

Für jede Verschiebung $d$ in einem festen beschränkten Intervall setze

$$
 \begin{aligned}
       z&=Z+d,\qquad \epsilon=\operatorname{sgn} z,\qquad
       v=z/(r_A\sqrt H),\\
       \Phi_d&=r_A\sqrt H\,P_\epsilon(v),\\
       A_d&=a_h^\epsilon
        \left\{R+d+\Phi_d
               +\Lambda\left(\mathcal K(z)+d_\epsilon(E_J(z)-1)\right)\right\}
                         +\epsilon b_h^\epsilon(E_J(z)-1).
 \end{aligned}                                                       \tag{12}
$$

Setze $A_d=0$ bei $h=0$ oder $z=0$, letzteres nach Stetigkeit. Wir wählen $H_0$ groß und danach die Obergrenzen für $u,\eta$ klein. Dann gilt

$$
    \operatorname{sgn} A_d=\operatorname{sgn}z\quad(h\ge1),\qquad
    c\min(1,qh)|z|\le |A_d|\le C\min(1,qh)|z|.                        \tag{13}
$$

Für den Beweis genügt $R+d+\Phi_d=z+O(u|z|)$ durch die Ableitung und $P_\pm(0)=B$. HochLeiter (2) und §2 geben für $Q$ eine feste untere Steigungsschranke. Es ist $\mathcal K(z)=O(|z|)$, $m_\pm=1+O(u)$, $\Lambda=1+O(u+H_0^{-1/2})$ und $E_J(z)-1=O(|z|/\sqrt J)$. Somit ist $A_d/a_h^\epsilon=Q(z)+O((u+H_0^{-1/2})|z|)$ durch (11). Dies zeigt (13) und die Funktionen sind gleichmäßig Lipschitz in $d$.

Genauer gilt im gesamten Bereich

$$
   |A_d-\Lambda Q(z)|\le C(1+|z|)^3
                      \big(\varepsilon+u/\sqrt H+H^{-3/2}\big).     \tag{14}
$$

Für diese Abschätzung können die Konstanten von $H_0$ abhängen. Nach der Flussbedingung in Konvergenz gilt
$R+d+\Phi_d=C_*m_\epsilon z+O(|z|/L+u z^2/\sqrt H)$ auf jeder Halbseite durch Taylorentwicklung an null. Außerdem ist $E_J(z)-1=-\sqrt{2/\pi}|z|/\sqrt J+O(|z|^3/J^{3/2})$. Die bei der unabhängigen Prüfung korrigierte Wahl des Faktors gibt exakt

$$
             1-b_J^*=(b_J^*d_0+P)\lambda_J.
$$

Der nach Abzug von $\Lambda Q$ verbleibende lineare Koeffizient bei $a_h^\epsilon=1$ und $b_h^\epsilon=P$ ist daher

$$
   C_*m_\epsilon(1-b_J^*)-
               (C_* b_J^*\epsilon d_\epsilon+P)\lambda_J
                        =O(u/\sqrt H)
$$

wegen $C_*,m_\epsilon=1+O(u)$ und $\epsilon d_\epsilon=d_0+O(u)$. Hierbei kommt der Zusatz $P$ aus dem letzten Term in (12), dessen Koeffizient nach (11) $\epsilon a_h^\epsilon(P+O(u+\varepsilon+e^{-cH}))$ ist. Der Ersatz des Faktors $a_h^\epsilon$ durch eins kostet höchstens $C(\varepsilon+e^{-cH})|z|$. Dies zeigt (14). Der Test [laufzeiten.py](laufzeiten.py) prüft die Identität des Faktors und die dritten Momente an rationalen Beispielen, außerdem die Lauf- und Affinrekursion sowie die Rückwärts- und Zyklusidentitäten. Die asymptotischen Abschätzungen sind getrennte Papierbeweise.

### 4.3 Getrennte Mittelung

Für die symmetrische Verschiebung $\xi_0$ aus HochLeiter §3 seien

$$
       \bar A=\mathbb E_{\xi_0}A_{\xi_0},\qquad
       \bar A^\pm=\mathbb E_{\xi_0}[A_{\xi_0}]^\pm .
$$

Die Verschiebung ist beschränkt und lässt sich beim Kind nach einem Lauf der Länge $l$ auf einen Abstand von höchstens $C v_l/A_*$ koppeln. Wie in Linear (24) gilt mit fester Konstante $D_0$

$$
          0\le\bar A^+-[\bar A]^+=[\bar A]^--\bar A^-
                                   \le C\mathbf1_{\{|Z|\le D_0\}} .  \tag{15}
$$

Für $h\ge1$ hat $\bar A$ bei $|Z|\ge\rho$ das Vorzeichen von $Z$. Dies gilt nach Wahl von $H_0$ in Abhängigkeit von der schon festgelegten kleinen Zahl $\rho$ und genügend kleinen $\eta,u$. Nur ein festes Intervall von $Z$ muss betrachtet werden. Dort haben beide $a_h^\epsilon$ die Form $(1-p^h)(1+O(\eta+u))$, auch bei kleinem $qh$. Das folgt durch Teleskopieren der Produkte bis $h$, mit Fehler $C(\eta+u)ql e^{-c ql}$ je Produkt $P_l$. Die Rechnung zu (13) und HochLeiter (4) zeigen daher auf diesem Intervall

$$
            A_d/(1-p^h)= C_p(Z+d)+O(\eta+u+H_0^{-1/2}) .
$$

Wegen der Ungeradheit von $C_p$ und der unteren Steigungsschranke in HochLeiter §2 folgt die Behauptung durch symmetrische Mittelung.

Für den Wechsel von $A_0$ auf $\bar A$ genügt bei allen Zeiten

$$
    |\bar A-A_0|\le C\left(
            u+(1+|Z|)^{-1/4}+J^{-1/2}\right).                        \tag{16}
$$

Im beschränkten Zentrum genügt die Lipschitzschranke in $d$. Außerhalb ist das Vorzeichen für alle Verschiebungen fest, also sind $a_h^\epsilon,b_h^\epsilon$ unverändert. Der lineare Teil mittelt sich genau heraus, die Ableitung von $\Phi_d$ kostet $Cu$ und die von $E_J$ höchstens $C/\sqrt J$. Für $\mathcal K$ gilt HochLeiter (7). Am Blatt $h=0$ verschwinden alle Testwerte.

## 5. Fehler der Laufrekursion

Für ein Paar von Funktionen $V^\pm$ auf den Kindern setze

$$
          \mathcal L(V^+,V^-)=\mathcal P_h+
                       \mathbb E_A^h (V^+)'+\mathbb E_B^h (V^-)' .
$$

Die Erwartung $\mathbb E_e^h$ zählt einen vollständigen Lauf des betreffenden Arms bis zur Länge $h$, ohne Normierung auf dieses Ereignis. Ein Strich bezeichnet den Kindzustand. Die wahre Rekursion ist $D_h=\mathcal L([D]^+,[D]^-)$. Wir beweisen

$$
 \begin{aligned}
    |\mathcal L([A_0]^+,[A_0]^-)-A_0|
            &\le C(\eta+u+H^{-3/2}),\\
    |\mathcal L(\bar A^+,\bar A^-)-\bar A|
            &\le C\left\{
             \frac1{A_*}+u e^{-cH}
             +\left(\frac uH+\frac{|U|}{A_* H}+H^{-3/2}\right)e^{-c|Z|/\sqrt H}
             +\left(\frac u{\sqrt H}+\frac{|U|}{A_*}\right)
                                       e^{-c|Z|}\right\}.
 \end{aligned}                                                       \tag{17}
$$

Diese Schranken gelten für die in §2.1 begrenzten Zustände einschließlich Übergängen zum ersten Austritt. Die Konstanten sind unabhängig von der späteren Verkleinerung der Obergrenzen für $\eta,u$.

### 5.1 Vergleich mit einem homogenen Schritt und lange gegnerische Läufe

In einem beliebigen festen Gebiet $|Z|\le C_9$ ist der Fehler mit oder ohne getrennte Mittelung höchstens

$$
             C\left(\varepsilon+\frac u{\sqrt H}+H^{-3/2}\right).
                                                                        \tag{18}
$$

Zum Beweis vergleiche bei fester Verschiebung $d$ mit der stationären Gleichung HochLeiter (3), multipliziert mit $\Lambda$ am Elternpunkt. Der Anfangsterm ist durch (7) erfasst. Der Austausch am Elternpunkt kostet (14). An den Kindern ist $|z'|\le C(1+|Z|+v_l)$ und $\varepsilon'\le\varepsilon+C(1+v_l)/A_*$. Für $v_l\le H/2$ bleiben $H'=H-v_l\ge H/2$ und $|\Lambda'-\Lambda|\le C(v_l/A_*+v_l H^{-3/2})$. Die Änderung der Argumente gegenüber dem homogenen Schritt und der Wahrscheinlichkeitsgewichte ist durch (6) kontrolliert, einschließlich der Verschiebung des Kindes bei gekoppelter Mittelung. Benutze (14) am Kind und die Lipschitzschranken der beiden Vorzeichenteile des stationären Wertes. Nach Summation kosten alle Polynomfaktoren in $v_l$ wegen der Gewichte $Cq e^{-c v_l}$ nur Konstanten. Die restlichen Werte $v_l>H/2$ und die im homogenen Vergleich zusätzlichen Längen $l>h$ kosten höchstens $C e^{-c'H}$ durch (13) und die lineare Schranke für $Q$. Das beweist (18).

Außerhalb eines genügend großen festen Intervalls werde das Vorzeichen von $Z$ mit $\epsilon$ bezeichnet, der zugehörige aktive Arm mit $e$, der Gegner mit $o$. Alle eigenen Laufkinder liegen trotz beliebiger Lauflänge bis $h$ auf derselben Halbseite, sogar außerhalb des für HochLeiter (6) nötigen Intervalls. Denn der Zuwachs in Richtung des Vorzeichens ist nach (5) und (6) mindestens $c v_l-C$. Auch die Verschiebung $d$ liegt im festen Träger. Dagegen kann ein gegnerischer Lauf das Vorzeichen ändern. Für seinen Beitrag sei $Q^{-\epsilon}$ der mit demselben Vorzeichen wie der gegnerische Beitrag versehene Teil, bei $\epsilon=+$ also $[Q]^-$ und bei $\epsilon=-$ entsprechend $[Q]^+$. Dann gilt

$$
 \begin{split}
 \big| \mathbb E_o^h(\bar A^{-\epsilon})'
       -\Lambda\mathbb E_{\zeta,\xi_0}
                    Q^{-\epsilon}(Z+\xi_0-\epsilon\alpha_o\zeta)\big|
   \le C e^{-c|Z|}
                  \left(\varepsilon+\frac u{\sqrt H}+H^{-3/2}\right).
 \end{split}                                                         \tag{19}
$$

Die rechte Erwartung benutzt die Faktoren des Elternpunkts. Ohne Mittelung gilt dieselbe Abschätzung bei fester Verschiebung null. Wiederhole die Kinderrechnung zu (18), jetzt nur für den gegnerischen Vorzeichenteil. Beide verglichenen Beiträge sind null, sofern $v_l<c_0|Z|$ bei genügend kleinem festem $c_0$ und genügend großem $|Z|$. Das gilt wegen (13) und der oberen Schranke $C(1+v_l)$ für die Argumentänderung. Bei den übrigen Längen liefert der exponentielle Schwanz zusätzlich den Faktor $e^{-c|Z|}$, auch nach Absorption der Polynomfaktoren in $v_l,|Z|$. Bei $v_l>H/2$ oder $l>h$ kann man den Schwanz zwischen $H$ und $|Z|$ aufteilen. Dies beweist (19) ohne eine Beschränkung der möglichen Lauflängen.

Im festen Gebiet und im mit $e^{-c|Z|}$ multiplizierten Ausdruck ist

$$
            \varepsilon\le C\left(
                    \frac{1+|U|+|Z|}{A_*}+\frac u{\sqrt H}\right),
$$

weil $|V|\le|U|+|Z|+Cu\sqrt H$ und $H/A_*\le Cu$. Somit sind die Kosten von (18), (19) in (17) enthalten.

### 5.2 Aufteilung auf einer Halbseite

Außerhalb des festen Intervalls aus §5.1 ist der gemittelte Wert genau

$$
 \bar A= F_h^\epsilon+a_h^\epsilon\bar\Phi+
       \Lambda a_h^\epsilon\delta_\epsilon(Z)
       +(\Lambda a_h^\epsilon d_\epsilon+\epsilon b_h^\epsilon)\bar E .
                                                                        \tag{20}
$$

Hier sind $\bar\Phi=\mathbb E_{\xi_0}\Phi_{\xi_0}$ und $\bar E=\mathbb E_{\xi_0}E_J(Z+\xi_0)$. Dies folgt aus (12), (9), HochLeiter (6) und der Zentrierung der Verschiebung. Für $A_0$ gilt dieselbe Darstellung mit ungemittelten $\Phi_0,E_J(Z)$ und $\mathcal K(Z)-d_\epsilon$ anstelle von $\delta_\epsilon(Z)$. Die Darstellung gilt an allen eigenen Laufkindern. Der erste Term erfüllt (10) und beseitigt damit den Anfangsterm $\mathcal P_h$ exakt.

Der dritte Term in (20) hebt den Hauptbeitrag aus (19) auf. Genauer gilt mit $\Delta_e$ dem gegebenenfalls abgeschnittenen Erwartungswert beim eigenen Lauf abzüglich des Elternwerts,

$$
 \begin{split}
 \big|\Delta_e(\Lambda a_h^\epsilon\delta_\epsilon(Z))
       -\Lambda\mathbb E_\zeta
            [\delta_\epsilon(Z+\epsilon\alpha_e\zeta)
                                     -\delta_\epsilon(Z)]\big|
     \le C e^{-c|Z|}\left(
             \varepsilon+\frac u{\sqrt H}+H^{-3/2}\right).          \tag{21}
 \end{split}
$$

Denn die Werte sowie die lokalen Lipschitzkonstanten in Argument und Parametern sind nach HochLeiter (6) für alle eigenen Kinder höchstens $C e^{-c|Z|}$. Dies gilt auch auf dem Vergleichssegment zwischen beiden Argumenten, da beide nur beschränkt gegen das Zentrum rücken können. Die Faktoren $a_h^\epsilon$ und am Kind $a_{h-l}^\epsilon$ lassen sich nach (11) durch eins ersetzen, bis auf Kosten derselben Größe. Wie in §5.1 wende (6) an und trenne die Werte $v_l>H/2$ bzw. $l>h$ ab. Dies gibt (21). Die Summe der beiden homogenen Hauptbeiträge aus (19), (21) ist null nach HochLeiter (8).

Für den ungemittelten Wert verwende $K_{\rm rest}(Z)=\mathcal K(Z)-d_\epsilon$. Auch hier ist die analoge stationäre Gleichung zum Ausgleich von (19) exakt, durch Subtrahieren des affinen Terms in HochLeiter (3). Es genügt nun die gröbere Schranke $C(\eta+u+H^{-3/2})$ rechts in (21) ohne den exponentiellen Faktor. Der Rest ist gleichmäßig beschränkt und Lipschitz im Argument, mit Parameterkosten $C(1+|Z|+v_l)v_l/A_*$. Hier ist $(1+|Z|)/A_*\le C(\eta+u)$ auf dem betrachteten Gebiet, da $|U|+|V|\le C(\eta+u)A_*$ aus den begrenzten Misserfolgszahlen und der Startbedingung folgt. Damit ergibt die gleiche Summation die gröbere Schranke.

### 5.3 Glatter Anteil

Für feste Verschiebung $d$ und das bisherige Vorzeichen gilt

$$
 \left|\mathbb E_e^h\Phi_d'-\Phi_d\right|
   \le C\left(\frac1{A_*}+u e^{-cH}
                         +\frac uH e^{-c|Z|/\sqrt H}\right).         \tag{22}
$$

Betrachte zunächst $r=r_A$ auch am Kind als fest. Für $t=ql$ führt der eigene Lauf die Parameteränderung $H\mapsto H-t$, $x_e\mapsto x_e+t/A_*$ mit $x_e=S_e/L$ herbei. Setze $\mathcal D=-\partial_H+A_*^{-1}\partial_{x_e}$. Dann ist nach Konvergenz

$$
              \mathcal D\Phi_d+\tfrac12 r^2 x_e^{-2}
                              \partial_R^2\Phi_d=0 .
$$

Die Skalierung in $R$ gibt wie in Linear §6.2 das Quadrat $r^2$. Für die Terme am Elternpunkt verwenden wir die vollständigen Momente in §3.1. Die erwarteten linearen Zeit- und Massenbeiträge sind $\mathbb E(qT_e)\mathcal D\Phi_d$, der lineare Höhenbeitrag ist null und der quadratische Höhenbeitrag ist nach (8) der negative Zeit- und Massenbeitrag, bis auf einen Fehler $C/A_*$. Tatsächlich gilt $|p_e q_e/(p q)-r^2|\le C|R|/A_*$ und $|\partial_R^2\Phi_d|\le C u e^{-c Z^2/H}/\sqrt H$. Es reicht wieder $|R|\le|Z|+Cu\sqrt H$.

Für die Taylorentwicklung selbst beschränke zunächst auf $t\le H/2$ und $l\le h$. Die Änderung der Höhe beträgt höchstens $C(1+t)$. Das vorzeichenbehaftete Argument kommt auf dem gesamten Segment dem Zentrum nur bis auf einen beschränkten Betrag näher, da der Zuwachs in Richtung des Vorzeichens mindestens $ct-C$ ist und die Änderung der Verschiebung höchstens $Cu(1+t)/\sqrt H$ kostet. Wie in Linear §6.2 sind die folgenden Ableitungen bis auf einen Faktor $C e^{-c' Z^2/H}$ beschränkt durch

$$
 \begin{aligned}
 |\partial_R^3\Phi_d|&\le u/H,\\
 |\mathcal D\partial_R\Phi_d|&\le u/H+1/A_*,\\
 |\mathcal D\partial_R^2\Phi_d|+|\mathcal D^2\Phi_d|
        &\le C(u/H^{3/2}+1/(A_*\sqrt H)+\sqrt H/A_*^2).
 \end{aligned}
$$

Das gemischte Glied erster Ordnung in Höhe und Zeit ist hier ausdrücklich zu berücksichtigen, weil die Laufzeit und der Höhenzuwachs voneinander abhängen. Nach Mittelung aller Reste kosten die benötigten Momente von $1+t$ nur feste Faktoren. Für die nicht mitentwickelten Längen $t>H/2$ und die im vollständigen Moment zusätzlich vorhandenen $l>h$ genügt $Cu e^{-cH}+C/A_*$, durch §3.1 und $|\Phi_d|\le Cu\sqrt H$ an Punkt und Kindern.

Nur beim ersten Arm ändert sich am Kind auch $r_A$. Seine Änderung ist $O((1+t)/A_*)$ mit Erwartung über die gezählten Längen von Größe $O(1/A_*^2+e^{-cH}/A_*)$, durch (5), das vollständige Martingalmittel und Taylorentwicklung der Funktion $\sqrt{p_A q_A/(p q)}$. Dabei haben die erste und zweite Ableitung in $U$ Größen $O(1/A_*)$ und $O(1/A_*^2)$ auf dem betrachteten Gebiet. Die Schranken für $\partial_r\Phi_d$, $\partial_r^2\Phi_d$, $\partial_R\partial_r\Phi_d$ und $\mathcal D\partial_r\Phi_d$ sind $Cu\sqrt H$, $Cu\sqrt H$, $Cu$ und $C(u/\sqrt H+\sqrt H/A_*)$. Entwickle deshalb einmal in $r$ am Kind und verwende bei der ersten Ableitung die Argumente und Parameter des Elternpunkts. Das kostet nach Mittelung höchstens $C/A_*$, beim nicht entwickelten Schwanz zusätzlich $Cu e^{-cH}$. Damit ist (22) gezeigt.

Beim Multiplizieren mit $a_h^\epsilon$ kommt nur $Cu e^{-cH}$ hinzu. Denn am eigenen Lauf bleibt $a_\infty^\epsilon$ fest. Der endliche Rest kostet für $t\le H/2$ höchstens $C e^{-cH}$ und $\Phi_d$ ist von Größe höchstens $Cu\sqrt H$. Die längeren Läufe werden wie zuvor behandelt. Bei der Mittelung über $d=\xi_0$ kostet der Wechsel der Verschiebung höchstens $C/A_*$.

### 5.4 Die ergänzende Wärmefunktion

Für $t=q l$ und $t\le H/2$ gilt mit der im Lauf benutzten Größe $Z$ und dem festen $d$ wieder die Taylorentwicklung in Höhe und Zeit, diesmal für $E_J(Z+d)$. Durch die Wärmegleichung heben sich die lineare Zeitableitung und die quadratische Höhenableitung auf, bis auf Kosten $C (u+\varepsilon) H^{-1}e^{-c|Z|/\sqrt H}$. Tatsächlich hat der unverschobene Höhenzuwachs Mittel null und zweites Moment $\mathbb E(q T_e)(1+O(u+\varepsilon))+O(1/A_*)$ nach (8). Der Anteil aus $\varepsilon$ ist gesondert zu behandeln. Die Änderung der Verschiebung ist durch (6) im Mittel und mit einem zusätzlichen Faktor $1+t$ höchstens $Cu/\sqrt H$. Daher ist ihr Einfluss mit der ersten bzw. zweiten Raumableitung höchstens $Cu H^{-1}e^{-c|Z|/\sqrt H}$. Die weiteren Taylorreste kosten $C H^{-3/2} e^{-c|Z|/\sqrt H}$, einschließlich der gemischten Ableitung nach Zeit und Höhe. Für die längeren Läufe und fehlenden Endlängen genügt dieselbe Schranke mit größerer Konstante, da der Exponentialabfall in $H$ hier mit dem Abfall im Höhenargument kombiniert werden kann. Letzterer gilt auch für alle eigenen Kinder wegen des einseitig begrenzten Rückgangs von $|Z|$.

Zur Behandlung von $\varepsilon$ genügt nun

$$
 \frac{\varepsilon}H e^{-c|Z|/\sqrt H}
    \le C\left(\frac1{A_*}
             +\frac{|U|}{A_* H}e^{-c|Z|/\sqrt H}\right)
$$

direkt aus $\varepsilon\le C(1+|U|+|Z|+u\sqrt H)/A_*$ und der Beschränktheit von $(|Z|/\sqrt H)e^{-c|Z|/\sqrt H}$. Die Parameteränderung von $\Lambda$ und $d_\epsilon$ kostet nach (6) und der Abschätzung für $b_J^*$ höchstens $C/A_*+C H^{-3/2} e^{-c|Z|/\sqrt H}$ nach Mittelung. Für $a_h^\epsilon$ und $b_h^\epsilon$ benutzt man ihre festen unendlichen Werte und den exponentiellen Rest wie in §5.3, jetzt mit dem zusätzlichen Abfall der Wärmefunktion im Argument. Der Wechsel der gekoppelten Verschiebung kostet wieder $C/A_*$. Dies gibt genau die noch erforderlichen Fehler für den letzten Term von (20), auch bei der ungemittelten Version mit der gröberen Schranke aus der ersten Zeile von (17). Zusammen mit §§5.1 bis 5.3 ist (17) bewiesen.

## 6. Vorzeicheninduktion

Fixiere $\rho>0$ klein genug für HochWege und für das positive Rechteck in §7. Wähle $H_0$ aus §4 und die festen Intervalle der bisherigen Abschätzungen. Wir beweisen (4) durch Induktion über die Zahl $h$ verbleibender Züge für alle Zustände (3). Beginne wieder mit einer der beiden Gleichheiten in (4), mit $N$ verbleibenden Zügen, und halte die Einheiten aus §2.1 fest.

Wähle die feste große Zahl $K$ wie unten angegeben. Bei $M\le2K$ genügt §3.2. Bei $M>2K$ verwenden wir an den Laufgitterpunkten mit $k=q(i+j)<K$ den Wert $A_0$, sonst $\bar A$, und schreiben für diese gemeinsame Testfunktion $\mathcal A$. Für die beiden Vorzeichenteile entstehen wie in Hilfssätze §2 die Sekantensteigungen zwischen $D_h$ und $\mathcal A$ am jeweiligen Kind. Bei Gleichheit gelte $\pi=1$ bei strikt positivem Wert und $\pi=0$ sonst, einheitlich für beide Eingänge und nur von den vorliegenden Präfixen abhängig. Bei jeder kleineren positiven Restzeit genügen die Vorzeichen der Induktionsannahme, (13) und §4.3 für HochWege (3). Bei $h=0$ verschwinden die beiden Testwerte und die echte Lücke, so dass wir alle dortigen Beiträge auslassen und die Auswahl für die Randrechnung frei entsprechend der Lage festlegen dürfen.

Die beiden Stapel werden bis zur jeweiligen Zeit $N$ vorbereitet. Das Ausrollen der Differenz von Laufrekursion und Testfunktion erfolgt wie in Hilfssätze §2 mit den beiden vorigen **Laufendpunkten** statt der vorigen Beobachtungszeiten. Tatsächlich hängt das Gewicht an einem Elternpunkt nur von den bis dahin gelesenen Präfixen ab. Der nächste Lauf wird mit der richtigen bedingten Verteilung auf dem betreffenden Stapel ergänzt. Es gibt je Kind auf jedem Stapel nur einen möglichen vorherigen Laufendpunkt. Der Anfangsterm $\mathcal P_h$ ist dabei in (17) enthalten. Die Ausrollung endet beim ersten Überschreiten der Misserfolgsschranke aus §2.1, bei $h=0$ oder wenn der nächste Lauf länger als die verbleibende Zeit dauert. Im letzten Fall gibt es in (2) keinen Kindterm.

Die Fehler an den ersten Austritten kosten insgesamt höchstens $C_\eta A_*^3 e^{-c_\eta A_*}$ wie in §2.1. Beim späteren Aufsummieren der getrennten Mittelung sind auch die Abweichungen direkt an diesen Austrittskindern in dieser Schranke enthalten, da jede der beiden eingehenden Gewichte höchstens eins ist. Im Übrigen haben alle gezählten Kinder beide vorigen Laufendpunkte innerhalb der zugelassenen Schranke, sofern der entsprechende Vorgänger vorhanden ist.

Im Bereich $k<K$ ergibt die erste Zeile von (17) mit HochWege (16) Kosten höchstens $C(K(\eta+u)+K^{-1/2})$. Eine Schicht $i+j=l\ge1$ hat Gesamtgewicht im Mittel höchstens $Cq$, die erste Schicht Gewicht eins. Die verbleibende Summe wird mit dem Integral in $k=ql$ verglichen. Hier ist $H> K$.

Beim Wechsel der Testfunktion sind an den Elternpunkten mit $k<K$ noch die über $K$ hinausführenden Kinder zu berücksichtigen. Jedes dieser Kinder braucht eine Laufzeit mit $t=q l_{\rm Lauf}\ge K-k$. Die Wahrscheinlichkeit samt einem beliebigen festen Polynomgewicht in $1+t$ ist höchstens $C e^{-c(K-k)}$. Für $t\le K/2$ ist $H'$ am Kind mindestens $K/2$. Dann liefert (16) mit $|Z'-Z|\le C(1+t)$ den zusätzlichen Fehler am Elternpunkt höchstens

$$
        C e^{-c(K-k)}\big(u+K^{-1/2}+(1+|Z|)^{-1/4}\big).
$$

Die längeren Läufe kosten pro Elternpunkt höchstens $C e^{-cK}$ wegen der gleichmäßigen Lipschitzschranke in der Verschiebung. Bis $k<K/2$ genügt schon der exponentielle Faktor. Für $K/2\le k<K$ gibt HochWege (4) nach Zerlegung in dyadische Intervalle bis zur Größe $\sqrt K$ einen zusätzlichen Faktor $C K^{-1/8}$ für $(1+|Z|)^{-1/4}$, multipliziert mit $Cq$ pro Schicht. Die Summe aller Wechselkosten ist daher höchstens $C(u+K^{-1/8})$.

Dabei werden an **jedem** Kind mit $k'\ge K$ zunächst die schon getrennt gemittelten Teile $\bar A^\pm$ eingesetzt, auch wenn der jeweilige Elternpunkt vor dem Wechsel liegt. Der Zusatz zu (16) ist dann höchstens der Term aus (15), der ebenfalls von $C(1+|Z'|)^{-1/4}$ überdeckt wird. Somit benutzen beide Eingänge am selben Kind dieselben Teile. Die nachträgliche Rückkehr zu den tatsächlichen Teilen des Mittelwerts liefert nach (15) nur den Beitrag mit der Differenz der beiden eingehenden Gewichte, da sich die beiden getrennten Teile zum ungetrennten Wert addieren und ihre Korrekturen entgegengesetzt sind. Dessen gesamte Kosten sind nach HochWege (5) höchstens

$$
                   C\big((K+1)^{-1/4}\log^2(K+2)+\sqrt u\big).
$$

Für die zweite Zeile von (17) summiere mit HochWege (16). Der Beitrag von $1/A_*$ ist höchstens $C(1+M)/A_*\le Cu$, ebenso wird $u e^{-cH}$ zu höchstens $Cu$ summiert. Der Faktor $e^{-c|Z|}$ ergibt nach HochWege (16) die zusätzliche Schranke $C/\sqrt{1+k}$, auch wenn man $|U|/\sqrt{1+k}$ in der Erwartung behält. Damit kosten die beiden Terme mit diesem Exponentialfaktor höchstens $Cu$, durch Summation von $u/\sqrt{H(1+k)}$ und $1/A_*$. Mit dem Faktor $e^{-c|Z|/\sqrt H}$ ergibt sich eine Schranke durch das Integral

$$
  C\int_0^M\left(
       \frac uH+\frac{\sqrt{1+k}}{A_* H}+H^{-3/2}\right)
                 \min\left(1,\frac{\sqrt H}{\sqrt{1+k}}\right)\,dk,
                        \qquad H=1+M-k .
$$

Die Summen mit Schrittweite $q$ haben dieselbe Schranke mit festen Faktoren und vernachlässigbaren Randtermen, da sich die Integranden auf einem solchen Schritt höchstens um feste Faktoren ändern. Die ersten beiden Bestandteile sind durch $Cu$ beschränkt, für den zweiten genügt die Integration von $1/(A_*\sqrt H)$. Der dritte ist wie in Linear §7 höchstens $C\log(M+2)/\sqrt{M+1}$.

Zusammen ergibt dies am Vergleichsstart

$$
  |D_N-A_0|
       \le C\left(
          K(\eta+u)+\sqrt u+K^{-1/8}
                 +(K+1)^{-1/4}\log^2(K+2)\right)
                      + C_\eta A_*^3 e^{-c_\eta A_*}.                \tag{23}
$$

Wähle zuerst $K$ hinreichend groß, dann $\eta$ hinreichend klein und schließlich die obere Schranke für $u$ klein genug, auch für den Vergleich in §3.2. Da $A_*\ge c/u$, werden die Kosten in (23) kleiner als die Hälfte der festen unteren Schranke für $|A_0|$ aus (13) am Start mit $|Z|=2\rho$ und $M>2K$. Dies beweist (4) durch Induktion über alle Restzeiten.

## 7. Abschluss über die Einzelbeobachtungen

Zum Vergleich der Massen gehen wir von den Läufen zurück zur ursprünglichen Lücke $G_n$. Setze ab dem gemeinsamen Anfang $q=q_0$, $p=p_0$, $P=\sqrt p$, $A_*=qL$ und $M=q(n+1)>1$. Verwende $X_i,Y_j,U_i,V_j$ aus HochWege §1 ab dem Ursprung. Wir benutzen jetzt auf dem Einzelgitter die Lage

$$
 \widetilde Z=\frac{\sqrt{p_A}}P Z^{\rm loc}=U_i-V_j+c_{ij},\qquad
 c_{ij}=\frac{\sqrt{p_A}}P\sqrt{1+q_A h}\,
                      B\left(\frac S L,\frac T L,\frac{h+1/q_A}L\right).
$$

Hier ist $h=n+1-i-j$. Bis zur Misserfolgsschranke von HochWege gelten für diese Lage die dortigen Voraussetzungen (1), (2). Im Vergleich zu §2.1 tritt zusätzlich $1/q_A$ im Zeitparameter auf. Seine Ableitung nach der Höhe in diesem Parameter kostet höchstens $C/A_*^2$, da $q_A$ mit $q$ vergleichbar ist. Mit $\sqrt H/A_*^2\le Cu\sqrt H/A_*$ und den entsprechenden Schranken für die Wurzel erhält man dieselben Grenzen. Die Funktion $f$ in HochWege §7 ist hier

$$
          \frac{\sqrt{p_A}}P \sqrt{1+q_A h}\,
                        b\left(\frac S L,\frac T L,\frac{h+1/q_A}L\right).
$$

Sie ist bei festem $U_i$ positiv und nicht zunehmend in jeder Beobachtungszeit. Die Abnahme durch die Wurzel hat relativ mindestens die Größe $c q/(1+qh)$ pro Schritt, die Veränderung des anderen Faktors kostet relativ höchstens $C/L$, und $(1+qh)/(qL)\le Cu$. Die Lipschitzschranke in der Höhe für $c_{ij}$ gilt auch zwischen den verglichenen Höhen, da bei festgehaltener Höhe im betrachteten Bereich die Misserfolgswahrscheinlichkeit mit $q$ vergleichbar bleibt.

Am Ursprung wächst $c_{00}$ mit $\tau=t-s$ und ist nichtnegativ, wie in Linear §8.2. Ist $c_{00}\ge2\rho$, genügt (4). Andernfalls bleibt $0\le c_{00}\le2\rho$ beim Erhöhen von $s$ bis $t$ erhalten. Nach (4) erfüllen die bei der echten Ableitung auftretenden Entscheidungen die Bedingung HochWege (3) mit fester Konstante $C_1$.

### 7.1 Negative Beiträge der Ableitung

Auf jedem offenen Intervall mit festen Entscheidungen gilt wie in Linear (29), jetzt mit $X_i=(q i-F_i)/P$,

$$
    -\frac{qL^2}P\,\partial_s G_n
        =q\,\mathbb E\sum_{i+j\le n} w_{ij}
                    \frac{L^2}{(s+i)^2}X_i\,d_{ij}.                 \tag{24}
$$

Bei identisch verschwindender Kindlücke wird $\pi=0$ für beide Eingänge gewählt. Hier zählt jede Beobachtung als Schritt. Die Größe $d_{ij}$ ist am Blatt eins und sonst die nichtnegative Differenz der positiven Teile der unskalierten Lücken an den beiden Geschwistern nach Wahl des ersten Arms.

Im Innern genügt die grobe Schranke für den positiven Teil nach einem Erfolg auf dem ersten Arm. Der positive Teil einer Lücke mit einem weiteren Schritt ist höchstens das Mittel ihres positiven Teils nach diesem Schritt auf dem ersten Arm. Ausrollen nur auf diesem Arm liefert an jedem inneren Punkt

$$
                  d_{ij}\le (p_A-p_B)_+
               +\frac C L\left(1+\sqrt{n q_A}\right).               \tag{25}
$$

Denn der erste Erfolg ändert das Mittel um höchstens $C/L$. Die Summe der danach noch möglichen bedingten Schrittvarianzen des Posteriormittels hat Erwartung höchstens $Cnq_A/L^2$, wegen der Martingaleigenschaft der Misserfolgswahrscheinlichkeit. Cauchy-Schwarz gibt (25).

Auf dem zugelassenen Gebiet und bei $X_i<0$ ist daher an einem aktiven inneren Punkt

$$
                 d_{ij}\le C(\sqrt M+\rho B_*)/L
$$

mit der Zufallsvariablen $B_*$ aus HochWege §7.2. Tatsächlich ist $U_i<0$ und $V_j\ge-C\rho B_*$ dort. Für $B_*\le\sqrt M$ genügt also $C\sqrt M/L$. Auf dem Rest ist $(-X_i)_+\le C\rho B_*$ und der Anteil mit dem zusätzlichen $B_*$ in der letzten Schranke kostet in der ganzen Summe höchstens $C q(n+1)^2\rho^2 e^{-c\sqrt M}/L\le C u\rho^2 M e^{-c\sqrt M}$. Dies benutzt den exponentiellen Schwanz von $B_*$.

Der übrige negative Betrag auf dem zugelassenen Gebiet ist nach HochWege (17) für die letzte und die inneren Schichten zusammen höchstens

$$
     C\rho\left(
        \frac{\log^2(2+M)}{\sqrt M}
              +\frac{\sqrt M}L
                   \sum_{l<n}\frac{\log^2(2+ql)}{\sqrt{1+ql}}\right)
     \le C\rho\left(\frac{\log^2(2+M)}{\sqrt M}
                            +u\log^2(2+M)\right).                    \tag{26}
$$

Beide Ausdrücke sind durch $C'\rho\sqrt M$ für $M\ge1$ beschränkt, mit von weiterer Verkleinerung von $\rho,u$ unabhängigen Konstanten.

Es bleibt die Ausnahme der zu vielen Misserfolge. Sei $F$ die Summe der Misserfolge beider vollständigen Stapel bis jeweils $n+1$. Ohne jede Höhenbeschränkung gilt $|X_i|+|Y_j|\le C(M+F)$ sowie nach (25) im Innern $d_{ij}\le C(1+M+F)/L$. Für letzteres benutze $q_A\le C(q+F/L)$. Die festen Momente von $F$ sind durch Polynome in $1+M$ beschränkt, durch dieselbe Rechnung wie in §3.2 mit faktoriellen Momenten. Nach HochWege §4.1 gilt $\Pr(F>\eta A_*)\le C_\eta e^{-c_\eta A_*}$. Deshalb kostet diese Ausnahme in (24) höchstens ein Polynom in $1+A_*$ mal $C_\eta e^{-c_\eta A_*}$ nach Cauchy-Schwarz, mit verkleinerter Konstante im Exponenten. Tatsächlich sind die Zählfaktoren $q(n+1)$ am Blatt und $q(n+1)^2/L$ im Innern höchstens $M$ bzw. $uM$. Diese Ausnahme wird beliebig klein für kleine obere Schranke von $u$ wegen $A_*\ge1/u$.

### 7.2 Positiver Beitrag

Für diesen letzten Schritt verwenden wir eine starke Induktion über die gesamte ursprüngliche Zugzahl in der Behauptung (1) bei gemeinsamem Anfangsmittel $p_0\ge7/8$. Die schon bewiesene Vorzeichenabschätzung (4) benutzte diese Induktion nicht. Es gilt bei $n\ge1$

$$
                         G_{n-1}(A^+,B)>0 .                          \tag{27}
$$

Falls $s+1\le t$, folgt dies aus dem kürzeren Fall und der strikten Mittelordnung, da $p_{A^+}>p$. Falls $s+1>t$, hat $A^+$ strikt größeren Erfolgsparameter und höchstens den Misserfolgsparameter von $B$, also strikte Dominanz. Beides gilt auch für $s=t$. Wenn $G_{n-1}(A,B^+)\ge0$, genügt der Austausch mit (27) bereits für $G_n>0$. Es verbleibt die offene Bedingung

$$
                         G_{n-1}(A,B^+)<0 .                          \tag{28}
$$

Auf diesem Gebiet haben die beiden Pfade aus ausschließlich eigenen Erfolgen auf den beiden Achsen jeweils Gewicht eins. Denn ein strikt bevorzugter Arm bleibt nach eigenem Erfolg bei einem Zug weniger strikt bevorzugt, direkt aus dem Austausch. Wir benötigen diese Aussage für die ersten sehr kleinen Höhen. Für spätere positive Höhen genügt die grobere Genauigkeit aus (4).

Betrachte auf der letzten Schicht $i+j=n$ die Punkte mit $n/3\le i,j\le2n/3$. Für jede der beiden Längen $m=i,j$ gibt es ein Ereignis auf dem zugehörigen Stapel mit Wahrscheinlichkeit mindestens $c/\sqrt M$, auf dem die ganze zugehörige Achse bis dahin aktiv ist und die Endhöhe $X_m$ bzw. $Y_m$ mindestens $c\sqrt M$ beträgt. Alle hier gebrauchten positiven Konstanten können unabhängig von weiterer Verkleinerung der Schranken für $\rho,u$ festgelegt werden.

Für $1<M\le M_0$ mit beliebig großem festem $M_0$ genügt die Folge von ausschließlich Erfolgen. Sie hat Wahrscheinlichkeit mindestens $p^m\ge e^{-C M_0}$ und erreicht $qm/P\ge c M$. Für $M>M_0$ fordern wir auf dem ersten Stapel zunächst $r=\lceil 1/q\rceil$ Erfolge und danach

$$
        X_l\ge \tfrac12+D q l\sqrt M/A_* \quad (r\le l\le m),
            \qquad X_m\ge c_0\sqrt M                               \tag{29}
$$

mit großer fester Konstante $D$ und kleiner fester Konstante $c_0>0$. Auf dem zweiten Stapel verlangen wir dasselbe mit $Y$.

In der Tat ist $U_l=L X_l/(s+l)$ und $V_l=L Y_l/(t+l)$ am gemeinsamen Anfang. Auf der ersten Achse gilt bei $X_l\ge0$ wegen $q_A\le q$ die untere Schranke $c_{l0}\ge-C l\sqrt M/L$ aus der Form $B=(y-x)b$. Auf der zweiten gilt $c_{0l}\le c_{00}+C l\sqrt M/L$ wegen der Abnahme von $f$ bei fester Höhe. Somit erzwingen (29), großes $D$ und kleines $\rho$ über (4) die benötigten strikten Vorzeichen ab $r$. Vorher genügen (27), (28) und die Erfolge. Die tatsächlichen Zustände auf den Achsen liegen in (3).

Zum Wahrscheinlichkeitsbeweis genügt zunächst

$$
       \mathbb E X_m=0,\qquad
       \mathbb E X_m^2\ge c M,\qquad
       \mathbb E X_m^4\le C M^2 .
$$

Die ersten beiden folgen durch Konditionieren auf die verborgene Misserfolgswahrscheinlichkeit $\theta$ und die Varianzformel für die Mischung von Binomialverteilungen. Insbesondere ist $\mathbb E\theta(1-\theta)=pq\,s/(s+1)$. Die vierte zentrierte Binomialmomentenschranke $C(m\theta+(m\theta)^2)$ folgt durch Ausmultiplizieren über unabhängige Summanden. Wegen $sq\ge1$ gilt $\mathbb E\theta^2\le Cq^2$ und $\mathbb E(\theta-q)^4\le C(q/s)^2$. Letzteres folgt etwa durch Integration der Schranke $C\exp(-c s\min(z^2/q,z))$ für $\Pr(|\theta-q|\ge z)$. Diese folgt aus HochWege §4.1 durch die exponentielle Markov-Ungleichung mit $\lambda=\pm c s\min(z/q,1)$ für eine genügend kleine positive Konstante $c$. Die Verschiebung des bedingten Mittels trägt also höchstens $Cm^4(q/s)^2\le C M^2$ bei. Dasselbe gilt für den zweiten Stapel.

Hölder gibt daraus $\mathbb E |X_m|\ge c\sqrt M$, und wegen des verschwindenden Mittels ist $\mathbb E(X_m)_+$ halb so groß. Ausschluss des Intervalls bis $c_0\sqrt M$ mit genügend kleinem $c_0$ und Cauchy-Schwarz liefern $\Pr(X_m\ge c_0\sqrt M)\ge c$. Bedingt auf einen solchen Endwert sind alle Wörter mit derselben Misserfolgszahl gleich wahrscheinlich. Wegen $F_m\le qm$ und $m\ge2r$ hat das erste Stück aus $r$ Erfolgen bedingte Wahrscheinlichkeit mindestens $(1-2q)^r\ge c$.

Die übrigen $m-r$ Schritte sind weiter austauschbar. Ziehe von jedem Schritt den Betrag $D q\sqrt M/A_*$ ab. Die Summe ist dann mindestens

$$
              c_0\sqrt M-qr/P-Dqm\sqrt M/A_*
                                \ge c_0\sqrt M/2
$$

für genügend großes $M_0$ und kleines $u$. Jeder Schritt ist nach oben durch $2q$ beschränkt. Nach dem Zyklusargument aus Hilfssätze §4 ist die bedingte Wahrscheinlichkeit ausschließlich positiver Teilsummen mindestens $c\sqrt M/(q m)\ge c/\sqrt M$. Zur Erinnerung, bei einer periodisch wiederholten Schrittfolge der Länge $d$ mit positiver Periodensumme $B$ steigt das Minimum aller künftigen Höhen einschließlich der aktuellen um insgesamt $B$ pro Periode. Jeder strikte Anstieg beginnt an einem Start mit ausschließlich positiven zukünftigen Teilsummen und beträgt höchstens die obere Schrittgrenze. Die Aussage folgt durch gleichverteilte zyklische Verschiebung. Da $qr/P-Dqr\sqrt M/A_*\ge1/2$, ergibt sich (29).

Beide Stapel sind unabhängig. Sind beide Achsen bis $i,j$ aktiv, so ist jeder Punkt im Rechteck aktiv. Im Innern liegen nämlich beide Vorgänger vor und genau einer der beiden Eingänge wird benutzt. Somit beträgt der positive Beitrag jedes dieser Endpunkte in der Erwartung vor dem Faktor $q$ in (24) mindestens $c/\sqrt M$. Die Zahl der betrachteten Endpunkte ist mindestens $c n$, da $q\le1/8$ und $M>1$. Ihr Beitrag zusammen ist mindestens $c_*\sqrt M$ mit $c_*>0$.

### 7.3 Wahl der Konstanten und Schluss

Wähle $\rho$ klein genug für die Wegabschätzungen, die Achsen in §7.2 und den Vergleich von (26) mit $c_*\sqrt M/2$. Dann wähle $K,\eta$ und die obere Schranke für $u$ wie in §6, bei Bedarf noch kleineres $u$ für die Ausnahmen in §7.1 und die Anforderungen in §7.2. Unter (28) und $0\le c_{00}\le2\rho$ folgt aus (24) strikt $\partial_s G_n<0$ auf allen offenen Intervallen mit festen Entscheidungen.

Bei festem $p,t$ ist die Lücke in $s$ stetig und stückweise rational mit endlich vielen Stücken, durch den endlichen Entscheidungsbaum. Falls sie bei einem $s<t$ nicht positiv wäre, müsste dort (28) gelten und $c_{00}<2\rho$ sein. Die Bedingung (28) gilt auf einer relativ offenen Umgebung, und die Schranke für $c_{00}$ bleibt bis $t$ erhalten. Auf dem nach rechts anschließenden Bereich mit (28) ist die Lücke strikt fallend. An dessen rechtem Endpunkt wäre sie also strikt negativ. Liegt der Endpunkt vor $t$, widerspricht dies dem bereits erledigten Fall außerhalb von (28). Bei $t$ widerspricht es der Symmetrie. Das beweist den Induktionsschritt und (1). $\square$
