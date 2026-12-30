# Die Gleichstandsschwelle bei einer festen Zahl von Zügen

Jonathan Radeck, Projekt Berry B, 30.12.2026. Mathematische Ausarbeitung durch OpenAI Codex. Papierbeweis. Dieser Text betrachtet eine Frage aus [Popawalas Abschnitt zur Horizontmonotonie](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/aa2359eb77098d6e927df427e6f201503f664d49/PROOF.md). Er gibt dort ein Gegenbeispiel zur unbeschränkten Aussage. Hier wird für alle festen Horizonte in einer Umgebung großer, relativ naher Konzentrationen ein strikt positives Ergebnis bewiesen.

## 1. Aussage

Für unabhängige Beta-Arme mit Mitteln $x,y$ und Konzentrationen $s,t$ sei $G_n$ die Differenz der optimal fortgesetzten erwarteten Gesamterträge bei vorgeschriebenem Start auf dem ersten bzw. dem zweiten Arm. Dabei zählt $n$ die Züge **nach** dem ersten. Bezeichne mit $y_n=y_n(x,s,t)$ das gegnerische Mittel mit $G_n=0$. Das Mittel existiert und ist eindeutig. Tatsächlich fällt $G_n$ streng in $y$, siehe §2. Bei $y\downarrow0$ ist der erste Start vorteilhaft, bei $y\uparrow1$ der zweite. Im ersten Fall kann man z.B. immer den ersten Arm ziehen, während der erzwungene zweite Start im Grenzfall eines sicher schlechten zweiten Arms nur $n$ nützliche Züge lässt. Im zweiten Fall vergleicht man $x+n$ mit $(n+1)y$. Für den ersten Grenzübergang genügt auch die Schranke $nx+(n+1)y$ für den erzwungenen zweiten Start, da höchstens $n$ vorbereitete Ergebnisse des ersten Arms benutzt werden.

**Satz 1.** Für jedes feste $0<p<1$ und jede feste ganze Zahl $n\ge0$ gibt es $\epsilon_0,c>0$ mit folgender Eigenschaft. Gilt
$$
  p\le x,\qquad 0<s<t,\qquad
  \epsilon=(1+t-s)/t+(x-p)\le\epsilon_0,
$$
so gilt
$$
  \boxed{\quad y_{n+1}-y_n\ \ge\ c\, (t-s)/t^2>0 .\quad}              \tag{1}
$$
Insbesondere ist am Gleichstand der erste Arm mit einem zusätzlichen Zug strikt besser. Die Konzentrationen dürfen beliebig nahe beieinanderliegen. Für irrationales $p$ oder rationales $p$ mit gekürztem Nenner größer als $n+1$ genügt auch $|x-p|$ in $\epsilon$, von beiden Seiten. Es wird keine in $n$ gleichmäßige Umgebung behauptet. Für festes $n,p$ wird die frühere Formel für gleiche Mittel aus [FesterHorizont](FesterHorizont.md) um das gegnerische Mittel am Gleichstand erweitert.

Setze $d=t-s$ und $z=t(x-p)$. Unsere genauere Aussage ist
$$
     t^2(y_m-x)=\beta_m(d,z)+O_{n,p}(d\epsilon),
                  \qquad 0\le m\le n+1 .                         \tag{2}
$$
Die Zahl $\beta_m$ ist durch ein endliches Minimum gegeben. Sie ist bei festem $d>0,z\ge0$ streng wachsend in $m$. Die Formel benutzt weder eine Mindestdistanz zwischen $p$ und benachbarten rationalen Zahlen beliebig hohen Nenners noch eine Annahme über gleichzeitig optimal gewählte Aktionen.

## 2. Die erste Rückkehr

Die Austauschgleichung aus [FesterHorizont §2](FesterHorizont.md) lautet mit vorzeichenbehaftetem negativem Teil
$$
 G_0=x-y,\qquad G_{m+1}=P_A[G_m]^++P_B[G_m]^-,
       \qquad [u]^+=\max(u,0),\quad [u]^-=\min(u,0).
$$
Die Operatoren mitteln nach einer Beobachtung am angegebenen Arm. Die strikte Ordnung in den Mitteln bei festen Massen folgt durch Induktion. Erhöht man $x$, wachsen alle vier Kinderlücken strikt, und im ersten Mittel wächst zudem das Gewicht des größeren Kindes. Gleichheit würde erfordern, dass auch nach der Erhöhung das eigene Erfolgskind nichtpositiv und schon zuvor das gegnerische Erfolgskind nichtnegativ ist. Das widerspricht der strikten Ordnung, da ein echter Erfolg bei fester Vorgeschichte den jeweiligen Arm verbessert. Formal wird hier zugleich für die Erhöhung der Erfolgsform oder die Verringerung der Fehlerform induziert. Die Aussage über $y$ folgt durch Vertauschung.

Schreibe $X_i=\sum_{l\le i}(\xi_l-p)$ für den zentrierten Gang bei unabhängigen Bernoulli-Versuchen mit festem Parameter $p$, $X_0=0$ und $T=\inf\{i\ge1:X_i\le0\}$. Unsere Konstanten sind
$$
 \begin{split}
 V_i&=\Pr(T>i),\qquad M_i=\mathbb E[X_i\,; T>i],
        \qquad g_i=\Pr(T=i,\ X_i=0)\quad (i\ge1),\\
 K_m&=\sum_{a+b=m} M_a V_b,\qquad D_m=\sum_{a+b=m} V_a V_b .
 \end{split}
$$
Hier ist $V_0=1$, $M_0=0$. Insbesondere ist $K_m$ genau $\kappa_{m+1}$ aus FesterHorizont. $V_i>0$ ist fallend im schwachen Sinn. $M_i$ ist schwach wachsend, weil beim ersten Austritt nur nichtpositive Werte verloren gehen und der Gang vor dem Abschneiden ein Martingal ist. Es gilt $M_1=p(1-p)>0$.

Für beliebige reelle $d,v,z$ definiere
$$
 \begin{split}
 T_m(d,v,z)={}&dK_m-vD_m\\
 &+\sum_{j=1}^m g_j\left(
 [T_{m-j}(d-j,v+jz,z)]^+
 +[T_{m-j}(d+j,v-jz,z)]^-\right).                                \tag{3}
 \end{split}
$$
Man beachte den Unterschied zwischen der Zeit $T$ und der mit einem Index versehenen Funktion $T_m$. Es ist $T_0=-v$. Die Funktion ist stetig, stückweise linear, schwach wachsend in $d$ und streng fallend in $v$, mit Abnahme mindestens $D_m$ je Einheit. Sie erfüllt $T_m(-d,-v,z)=-T_m(d,v,z)$ durch Induktion.

**Satz 2.** Bei $s=t-d$, $x=p+z/t$, $y=x+v/t^2$ und festen reellen $d,v,z$ gilt
$$
         t^2G_m\ \longrightarrow\ T_m(d,v,z).                     \tag{4}
$$
Diese Rekursion für beliebige Vorzeichen von $z$ liefert auch die eindeutige Grenzschwelle für jedes feste Tripel $(p,d,z)$, indem man (3) in $v$ gleich null setzt. (1) wird hier für $z\ge0$ sowie für fehlende Nullrückkehr gezeigt.

**Beweis von (4).** Wir führen die Argumente zugleich für die später benötigte gleichmäßige Abschätzung aus. Sei $H=n+1$ fest, $d>0$, $|v|\le C d$, $|z|/t$ und $(1+d)/t$ klein. Die Behauptung für feste, auch negative Parameter in (4) erhält man auf demselben Weg mit $1+|d|+|v|+|z|$ beschränkt. Für $a,b$ Beobachtungen bezeichne $X_a,Y_b$ die zum festen $p$ zentrierten Erfolgszahlen. Bei tatsächlichen Beta-Posteriormitteln $x_a,y_b$ gilt
$$
 x_a=x+\frac{X_a-a z/t}{t-d+a},\qquad
 y_b=y+\frac{Y_b-b(z/t+v/t^2)}{t+b}.
$$

Am Knoten mit noch $l+1$ Zügen hat $G_l$ für $X_a\ne Y_b$ das Vorzeichen von $X_a-Y_b$. Dies gilt auf dem gesamten endlichen Baum für hinreichend kleine $(1+d+|z|)/t$. Denn $tG_l$ weicht um $O_{H,p,C}((1+d+|z|)/t)$ von $f_l(X_a-Y_b)$ ab, wobei
$$
 f_0(u)=u,\qquad
 f_{l+1}(u)=\mathbb E [f_l(u+\xi-p)]^+
                   +\mathbb E [f_l(u-\xi+p)]^- .
$$
Die Abschätzung folgt am Blatt direkt, danach durch Induktion über die Lipschitz-stetigen Abschneidungen. Die Funktionen sind ungerade und streng wachsend. Für $u\ge0$ wächst der eigene Erfolgsterm strikt und die übrigen sind schwach wachsend. Es gibt im festen Baum nur endlich viele von null verschiedene Argumente.

Sei $R_m(A,B)$ die Summe über $a+b=m$ von
$$
   \mathbb E_{A,B}\big[(x_a-y_b)\,
     \mathbf1_{\{X_1,\ldots,X_a>0\}}
     \mathbf1_{\{Y_1,\ldots,Y_b>0\}}\big],
$$
jetzt mit den **tatsächlichen** prädiktiven Verteilungen. Leere Bedingungen sind erfüllt. Schreibe $g^A_j,g^B_j$ für die entsprechenden Wahrscheinlichkeiten der ersten Rückkehr auf null aus strikten positiven Präfixen. Der Posterior nach einer solchen Rückkehr ist eindeutig, mit genau $jp$ Erfolgen in $j$ Zügen. Er heiße $A_j$ bzw. $B_j$. Punkte mit nichtganzzahligem $jp$ werden in Rückkehrsummen weggelassen.

Dann gilt exakt
$$
 \begin{split}
 G_m(A,B)=R_m(A,B)&+\sum_{j=1}^m g^A_j [G_{m-j}(A_j,B)]^+\\
                  &+\sum_{j=1}^m g^B_j [G_{m-j}(A,B_j)]^- .       \tag{5}
 \end{split}
$$
Hierzu rolle die Austauschgleichung nur bis zur ersten nichtpositiven Präfixsumme eines Stapels oder bis zum Blatt aus. An einem inneren Gitterpunkt mit beiden Präfixen strikt positiv kommen von den beiden Vorgängern der positive und der negative Teil desselben Werts an. Die Wortwahrscheinlichkeiten sind identisch, beide Teile addieren sich zum Wert. Auf den Achsen mit einem strikten Präfix kommt nur der passende Teil an, der wegen der Vorzeichenregel ebenfalls der ganze Wert ist. Die Aussage folgt schichtweise ab dem Ursprung. Beim ersten Austritt eines Stapels trifft sein Beitrag auf null, falls der andere Stapel positiv oder der Austritt strikt negativ ist. Übrig bleiben nur Rückkehrpunkte auf den Achsen. Dort bleibt der passende abgeschnittene Wert stehen, auch wenn beide Arme später wieder null erreichen. So zählt (5) keinen Gitterpunkt doppelt.

Die Hauptterme sind
$$
 \begin{split}
 g_j^A,g_j^B&=g_j+O_{H,p,C}((1+d+|z|)/t),\\
 t^2 R_m(A,B)&=d K_m-vD_m+
          O_{H,p,C}\big((d+|v|)(1+d+|z|)/t\big).                 \tag{6}
 \end{split}
$$
Für die zweite Zeile vergleiche mit zwei identischen Armen der Masse $t$ und des Mittels $x$. Für diese ist die Summe null durch Vertauschung. An jedem Blatt beträgt die Änderung des ersten Mittels $d(X_a-a z/t)/((t-d+a)(t+a))$, die des zweiten $v/(t(t+b))$. Die Änderung der Wortgewichte ist $O_H((d+|v|)/t^2)$, da sich die einzelnen prädiktiven Wahrscheinlichkeiten nur um diesen Betrag ändern. Sie wird mit einer ursprünglichen Mittelwertdifferenz $O_H(1/t)$ multipliziert. In den geänderten Blattwerten kann man die Gewichte durch die Bernoulli-Gewichte bei $p$ ersetzen, mit Fehler der angegebenen Ordnung. Damit folgt (6). Für feste reelle Parameter gilt die zweite Zeile mit Fehler $O(1/t)$.

Nach Rückkehr auf beiden Stapeln zu den Indizes $i,j$ sind die neue Massendifferenz $d+j-i$ und die mit $t^2$ multiplizierte neue Mittelwertdifferenz zugunsten des zweiten Arms
$$
 v\frac{t}{t+j}+\frac{i z t}{t-d+i}-\frac{j z t}{t+j}
       =v+(i-j)z+O_H((|v|+(1+|d|)|z|)/t).
$$
Die neuen Restgänge werden weiterhin zum selben $p$ zentriert. Die Abschätzung (6) gilt dort mit lokaler Konzentration $t+j$ anstelle von $t$ und entsprechend angepassten Parametern. Für feste $d,v,z$ entsteht nur $O(1/t)$ Fehler nach Multiplikation mit $t^2$. Einsetzen in (5) und Induktion liefern (4), auch für negative $d$. Die Aussage über die Nullstelle folgt durch strikte Monotonie und Einsetzen zweier fester Zahlen beiderseits der Grenznullstelle. $\square$

## 3. Ein endliches Minimum und sein strikter Zuwachs

Seien jetzt $d>0,z\ge0$. Im folgenden Minimum wird nur am zweiten Stapel über das Weitergehen bei einer Rückkehr entschieden. Starte mit $u_0=1$. Für $j\ge1$ ist $u_j$ gleich null oder gleich $\sum_{i=1}^j g_i u_{j-i}$. So kann man bei jeder Nullrückkehr abhängig von der absoluten Zeit weitergehen oder abbrechen. Die Wahrscheinlichkeit einer beibehaltenen Rückkehr bei $j$ ist $u_j$. Bei einer strikt negativen Summe ist immer Schluss.

Definiere für einen solchen Plan
$$
 Q_m(u)=\sum_{j=0}^m u_j \{(d+j)K_{m-j}-(v-jz)D_{m-j}\},
 \qquad L_m(d,v,z)=\min_u Q_m(u).
$$
Die Zerlegung nach der ersten Rückkehr ergibt
$$
 L_m=dK_m-vD_m+\sum_{j=1}^m g_j [L_{m-j}(d+j,v-jz,z)]^- .         \tag{7}
$$
In der Tat ist der beste Restplan nur von der absoluten Zeit der erreichten Rückkehr abhängig, da die Restparameter $d+j,v-jz$ genau von dieser Zeit abhängen. Die rekursiven Minimalentscheidungen für denselben Zeitpunkt widersprechen einander nicht.

Die Nullstelle von (7) ist
$$
 \boxed{\quad\beta_m(d,z)=
     \min_u\frac{\sum_{j=0}^m u_j ((d+j)K_{m-j}+jzD_{m-j})}
                  {\sum_{j=0}^m u_j D_{m-j}}.\quad}              \tag{8}
$$
Sie ist schwach wachsend in $d$, da alle Quotienten diese Eigenschaft haben. Der Plan, der alle Rückkehren abschneidet, zeigt $0\le \beta_m\le dK_m/D_m$. Für $m\ge1$ gilt $\beta_m>0$ wegen $u_0=1$ und $K_m>0$. Außerdem ist $T_m\ge L_m$ durch Induktion über (3) und (7).

**Zuwachslemma.** Für jedes feste $m$ gibt es ein $b_{m,p}>0$ mit
$$
             \beta_{m+1}(d,z)\ge\beta_m(d,z)+b_{m,p}\,d           \tag{9}
$$
für alle $d>0,\ z\ge0$. Wähle $v=\beta_m(d,z)$ und einen optimalen Plan für $L_{m+1}$, der nur Rückkehren mit $v-jz\ge0$ beibehält. Das ist möglich, weil bei negativem $v-jz$ jeder Beitrag ab diesem Zeitpunkt positiv wäre. Betrachte die Faltungen
$$
 W_i=\sum_{j=0}^i u_j V_{i-j},\qquad
 R_i=\sum_{j=0}^i (v-jz)u_j V_{i-j}.
$$
Das Symbol $R_i$ ohne Argumente steht hier nur für diese Zahlen. $W_i$ ist die Überlebenswahrscheinlichkeit bis $i$ nach Zerlegung an der letzten beibehaltenen Rückkehr. $R_i$ ist der Erwartungswert von $v-jz$ am letzten solchen Zeitpunkt auf den überlebenden Wörtern, sonst null. Beide Folgen sind daher nichtnegativ und schwach fallend. Es gilt $W_i\ge V_i$ und $R_i\le v W_i$.

Schreibe $*$ für die Faltung von Folgen ab null und $ju$ für die Folge mit Einträgen $j u_j$. Dann gilt
$$
     Q_l(u)=d(M*W)_l+ (K*(ju))_l-(V*R)_l .
$$
Mit $\Delta f_m=f_{m+1}-f_m$ folgt
$$
 \begin{split}
 \Delta(M*W)_m
 &=\sum_{i=0}^m(M_{i+1}-M_i)W_{m-i}
       \ge M_{m+1} W_m,\\
 \Delta(V*R)_m
 &= V_{m+1}R_0+\sum_{i=0}^m V_{m-i}(R_{i+1}-R_i)
       \le V_{m+1}R_{m+1}\le V_{m+1}vW_m.
 \end{split}
$$
$K$ ist schwach wachsend durch die erste Rechnung mit $W=V$, also ist der mittlere Beitrag zu $\Delta Q_m$ nichtnegativ. Wegen $Q_m(u)\ge L_m=0$ erhalten wir
$$
 L_{m+1}\ge dV_m\big(M_{m+1}-V_{m+1}K_m/D_m\big)>0.             \tag{10}
$$
Die Klammer ist für $m=0$ gleich $M_1$. Für $m>0$ gilt
$K_m<M_m\sum_{i=0}^m V_i$ wegen des Summanden mit $M_0=0$ und $D_m\ge V_{m+1}\sum_{i=0}^m V_i$. Teilen der rechten Seite durch $\sum_{i=0}^{m+1}D_i$, eine obere Schranke der absoluten Steigung aller Pläne, gibt (9). $\square$

**Warum das Minimum genügt.** Für $v\ge\beta_m(d,z)$ gilt $T_m=L_m$. Wir zeigen dies induktiv. Für $m=0$ ist es klar. An jeder ersten Rückkehr des ersten Arms ist der positive Teil in (3) null. Bei $d-j\le0$ folgt das aus $v+jz\ge0$, der Monotonie und $T_{m-j}(0,0,z)=0$. Bei $d-j>0$ folgt es aus $v+jz\ge\beta_m(d,z)>\beta_{m-j}(d-j,z)$ nach (9) und der Induktionsannahme. Bei Rückkehr auf dem zweiten Arm stimmen die negativen Teile ebenfalls überein. Für $v-jz\ge\beta_{m-j}(d+j,z)$ gilt die Induktionsannahme. Andernfalls gilt $T_{m-j}\ge L_{m-j}>0$. Damit fallen (3) und (7) zusammen. Insbesondere ist $\beta_m$ die genaue Nullstelle von (3), und (9) beweist die behauptete Steigerung in der Grenzrechnung.

## 4. Gleichmäßiger Übergang zu endlichen Konzentrationen

Wir zeigen für festes $H=n+1$ und $C>0$ bei $d>0$, $z\ge0$, $0\le v\le Cd$ und hinreichend kleinem $\epsilon=(1+d+z)/t$
$$
   t^2 G_m=T_m(d,v,z)+O_{H,p,C}(d\epsilon),\qquad 0\le m\le H.   \tag{11}
$$
Ist kein $jp$ ganzzahlig für $1\le j\le H$, so folgt (11) unmittelbar aus (5) und (6), auch für negatives $z$ mit $|z|$ in $\epsilon$. In diesem Fall gilt in §3 einfach $\beta_m=dK_m/D_m$.

**Grober Fehler an allen Rückkehrpunkten.** Setze $R=1+d+z$. Für $i+j+h\le H$ gilt
$$
 t^2G_h(A_i,B_j)=T_h(d+j-i,v+(i-j)z,z)+O_{H,p,C}(R\epsilon).      \tag{12}
$$
Dies schließt $i=0$ bzw. $j=0$ mit dem unveränderten Arm ein. Die lokalen Massendifferenzen sowie die mit $t^2$ multiplizierten Mittelwertdifferenzen sind $O_{H,p,C}(R)$, letztere mit Fehler $O_{H,p,C}(R\epsilon)$ gegenüber $v+(i-j)z$ nach §2. Die zu $p$ gemessenen Mittelverschiebungen sind $O_{H,p,C}(R/t)$. Der direkte Gewichtsvergleich aus (6) gilt daher auch hier, selbst wenn $d+j-i$ negativ ist. Skalieren mit $t^2$ statt mit $(t+j)^2$ verändert die Hauptterme nur um $O_{H,p,C}(R/t)$. Die Rückkehrwahrscheinlichkeiten haben Fehler $O_{H,p,C}(\epsilon)$ und multiplizieren Werte der Größenordnung höchstens $O_{H,p,C}(R)$ auf der skalierten Ebene. Somit ergibt die Induktion über (5) wegen der Lipschitz-Konstante eins der Abschneidungen genau (12). Die Verschiebungen $i,j$ addieren sich, weil nach jeder Rückkehr die gesamte bisherige Erfolgszahl auf dem betreffenden Stapel feststeht.

**Verfeinerung an der Wurzel.** Sei $\delta>0$ eine hinreichend kleine feste Zahl. Bei $d\ge\delta(1+z)$ genügt bereits (12) mit $i=j=0$. Andernfalls gilt für alle ganzen $k\ge1$, $h\ge1$ bis $H$
$$
              T_h(k,-kz,z)\ge k(K_h+zD_h).
$$
Denn $T_h$ ist bei nichtnegativer erster und nichtpositiver zweiter Eingabe nichtnegativ. In (3) verschwinden deshalb alle negativen Teile bei diesen Argumenten. Für $(-k,kz,z)$ gilt die entgegengesetzte Schranke durch Antisymmetrie. Wegen der Endlichkeit des Baums ist $T_h$ gleichmäßig Lipschitz-stetig in den ersten beiden Variablen, unabhängig von $z$. Die Verschiebung der ersten beiden Argumente um $(d,v)$ kostet also höchstens $O_{H,p,C}(d)$. Da $K_h,D_h>0$, haben die beiden Rückkehrkinder vor dem Blatt bei kleinem $\delta$ einen Vorzeichenabstand von mindestens $c_{H,p}(1+z)$. Der grobe Fehler $O_{H,p,C}(R\epsilon)$ erhält diese Vorzeichen bei genügend kleinem $\epsilon$. Somit verschwinden in (5) wie auch in (3) die Beiträge aller Rückkehren vor dem Blatt.

Am Blatt $k=m\ge1$ kann der erste Arm nach seiner Rückkehr kein größeres Mittel als $y$ besitzen, weil $x_m=x-mz/(t(t-d+m))\le x\le y$. Auch $T_0(d-m,v+mz,z)\le0$. Am gegnerischen Rückkehrblatt ist der echte abgeschnittene Wert nach Multiplikation mit $t^2$ genau
$$
        \frac{t}{t+m}[mz-v]^-,\qquad |[mz-v]^-|\le v\le Cd .
$$
Der Fehler durch Faktor und Rückkehrwahrscheinlichkeit ist daher $O_{H,p,C}(d\epsilon)$. Die scharfe Abschätzung (6) an der Wurzel gibt (11). Für $m=0$ ist (11) exakt.

**Abschluss.** Wähle $C>1+\max_{m\le H}K_m/D_m$. Für $m\ge1$ liegt $\beta_m$ um mindestens eine feste positive Konstante mal $d$ von beiden Enden des Intervalls $[0,Cd]$ entfernt, unten wegen (8) und $\sum u_jD_{m-j}\le\sum D_j$. Aus (11) und der Mindestabnahme $D_m$ in (3) folgt (2) durch Einsetzen von $\beta_m\pm C_3d\epsilon$ für ein genügend großes festes $C_3$. Für $m=0$ ist (2) exakt. Nun folgt (1) aus (9). $\square$

## 5. Nachrechnen

Bei $p=1/2$ gilt $g_2=1/4$. Man erhält $\beta_1=d/4$ und
$$
     \beta_2=\min(d/2,\ 3d/8+z/2)\qquad(z\ge0).
$$
Der Knick liegt bei $z=d/4$. Das Programm [wechsel.py](wechsel.py) prüft (3) unabhängig über den erwarteten Gesamtertrag, indem es die beiden Koeffizienten von $1/t$ und $1/t^2$ bei jeder Entscheidung lexikographisch vergleicht. Weiter prüft es (8) durch Aufzählung aller Rückkehrpläne für 1.568 Wurzeln, die vorhergesagte Richtung in 294 endlichen Beispielen und die tatsächliche Richtungsumkehr in Popawalas Gegenbeispiel bei kleinen Massen. Es benötigt keine Simulation. Alle Aussagen beziehen sich ausschließlich auf das endliche Bernoulli-Banditenproblem. Die allgemeine Berry-Vermutung bleibt offen.
